"""Executable SQLite 3 verification harness paired with SqlRewriteGuard.lean.

Demonstrates:
1. Unsound LLM query rewrite (`NOT IN` -> `NOT EXISTS`) when a column is nullable
   (matches Theorem 1: `not_in_rewrite_unsound`).
2. Schema-gated soundness when `NOT NULL` and `STRICT` integer storage are
   enforced on both columns (matches Theorem 2: `not_in_rewrite_sound_when_not_null`).
3. A minimal schema gate that inspects `pragma_table_info(?)`,
   `pragma_table_list(?)`, and `EXPLAIN` collation metadata. The rewrite is
   allowed only when both tables are `STRICT` and both columns are `NOT NULL`
   integers with the same collation. Non-`STRICT` tables, `TEXT`, and every
   other non-integer affinity fail closed: Theorem 2 covers only non-null `Int`
   values.
4. Rejection of the `OR true` cross-tenant leak in `or_injection_breaks_naive_where`
   (session tenant 1, row 101 of tenant 2). The conjunction does not return that row.
5. Rejection of the collation-mismatch cross-tenant leak (`COLLATE NOCASE` vs
   `COLLATE BINARY` on `NOT NULL` text columns, returning row 101 of tenant 2
   under `NOT EXISTS` when `NOT IN` drops it).
"""

from __future__ import annotations

import re
import sqlite3
from dataclasses import dataclass

_IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_COLL_ENC = re.compile(r"-(?:8|16le|16be)$", re.IGNORECASE)


@dataclass(frozen=True)
class GateDecision:
    allowed: bool
    reason: str


@dataclass(frozen=True)
class TenantRow:
    row_id: int
    tenant_id: int
    payload: int


def rls_conjunction(
    session_tenant: int,
    rows: list[TenantRow],
    query_pred,
) -> list[TenantRow]:
    """Rows kept by `rlsCheck && queryPred` (Lean theorem `rls_tenant_isolation_sound`)."""
    return [row for row in rows if row.tenant_id == session_tenant and query_pred(row)]


def reject_or_injection(
    session_tenant: int,
    rows: list[TenantRow],
    query_pred,
) -> GateDecision:
    """Refuse a disjunction that returns another tenant.

    The counterexample in `or_injection_breaks_naive_where` is session tenant 1
    and row `(rowId := 101, tenantId := 2, payload := 42)` with predicate `true`.
    `rlsCheck || true` keeps that row. The conjunction does not.
    """
    leaked = [
        row
        for row in rows
        if row.tenant_id == session_tenant or query_pred(row)
    ]
    foreign = [row for row in leaked if row.tenant_id != session_tenant]
    if foreign:
        shown = ", ".join(str(row.row_id) for row in foreign)
        return GateDecision(
            False,
            "Blocked: disjunction returns cross-tenant row(s) " + shown + ".",
        )
    return GateDecision(True, "Disjunction returned no cross-tenant row.")


def _validate_identifiers(table: str, col: str) -> None:
    if _IDENT.fullmatch(table) is None or _IDENT.fullmatch(col) is None:
        raise ValueError(f"Invalid SQL identifier: {table}.{col}")


def _notnull_flag(conn: sqlite3.Connection, table: str, col: str) -> int | None:
    _validate_identifiers(table, col)
    rows = conn.execute(
        'SELECT name, "notnull" FROM pragma_table_info(?)', (table,)
    ).fetchall()
    target = col.lower()
    for name, notnull in rows:
        if str(name).lower() == target:
            return int(notnull)
    return None


def _declared_type(conn: sqlite3.Connection, table: str, col: str) -> str | None:
    _validate_identifiers(table, col)
    rows = conn.execute(
        "SELECT name, type FROM pragma_table_info(?)", (table,)
    ).fetchall()
    target = col.lower()
    for name, declared in rows:
        if str(name).lower() == target:
            return "" if declared is None else str(declared)
    return None


def _sqlite_affinity(declared: str) -> str:
    """SQLite column affinity. Only INTEGER is covered by the proved rewrite."""
    upper = declared.upper()
    if "INT" in upper:
        return "INTEGER"
    if "CHAR" in upper or "CLOB" in upper or "TEXT" in upper:
        return "TEXT"
    if declared.strip() == "" or "BLOB" in upper:
        return "BLOB"
    if "REAL" in upper or "FLOA" in upper or "DOUB" in upper:
        return "REAL"
    return "NUMERIC"


def _table_is_strict(conn: sqlite3.Connection, table: str) -> bool | None:
    _validate_identifiers(table, "col")
    rows = conn.execute(
        "SELECT name, type, strict FROM pragma_table_list(?)", (table,)
    ).fetchall()
    target = table.lower()
    matches = [
        (str(kind).lower(), int(strict))
        for name, kind, strict in rows
        if str(name).lower() == target
    ]
    if not matches:
        return None
    return all(kind == "table" and strict == 1 for kind, strict in matches)


def _column_collation(conn: sqlite3.Connection, table: str, col: str) -> str | None:
    _validate_identifiers(table, col)
    try:
        plan = conn.execute(
            'EXPLAIN SELECT "' + col + '" = ? FROM "' + table + '"', ("",)
        ).fetchall()
    except sqlite3.Error:
        return None
    result_idx = next(
        (idx for idx, row in enumerate(plan) if row[1] == "ResultRow"), len(plan)
    )
    for row in reversed(plan[:result_idx]):
        if row[1] == "Eq":
            raw = row[5]
            if not raw:
                return "BINARY"
            return _COLL_ENC.sub("", str(raw)).upper()
    return None


def schema_allows_not_in_to_not_exists(
    conn: sqlite3.Connection,
    outer_table: str,
    outer_col: str,
    inner_table: str,
    inner_col: str,
) -> GateDecision:
    """Permit `NOT IN -> NOT EXISTS` only for NOT NULL integer columns in STRICT tables with matching collation.

    Theorem `not_in_rewrite_sound_when_not_null` is an integer proof. Non-STRICT
    tables, TEXT, and any other affinity fail closed because SQLite INTEGER
    affinity alone does not prevent storing non-integer values.
    """
    for table, col in ((outer_table, outer_col), (inner_table, inner_col)):
        flag = _notnull_flag(conn, table, col)
        if flag is None:
            return GateDecision(False, f"Column {table}.{col} not found in schema.")
        if flag != 1:
            return GateDecision(
                False,
                f"Blocked: {table}.{col} is nullable; SQL 3-valued logic breaks NOT IN -> NOT EXISTS.",
            )
    outer_collation = _column_collation(conn, outer_table, outer_col)
    inner_collation = _column_collation(conn, inner_table, inner_col)
    if outer_collation is None or inner_collation is None:
        return GateDecision(
            False,
            "Blocked: could not resolve column collation for comparison safety check.",
        )
    if outer_collation != inner_collation:
        return GateDecision(
            False,
            f"Blocked: collation mismatch ({outer_table}.{outer_col} is {outer_collation}, "
            f"{inner_table}.{inner_col} is {inner_collation}); "
            "NOT IN -> NOT EXISTS changes comparison collation.",
        )
    for table, col in ((outer_table, outer_col), (inner_table, inner_col)):
        declared = _declared_type(conn, table, col)
        affinity = None if declared is None else _sqlite_affinity(declared)
        if affinity != "INTEGER":
            shown = "unresolved" if affinity is None else affinity
            return GateDecision(
                False,
                "Blocked: the proved rewrite is for non-null integers "
                f"({table}.{col} has {shown} affinity).",
            )
    for table in (outer_table, inner_table):
        if _table_is_strict(conn, table) is not True:
            return GateDecision(
                False,
                f"Blocked: table {table} is not STRICT; SQLite INTEGER affinity "
                "does not enforce integer storage.",
            )
    return GateDecision(
        True,
        "Allowed: STRICT schema enforces NOT NULL integers on both columns "
        f"with matching {outer_collation} collation "
        "(Theorem 2: not_in_rewrite_sound_when_not_null).",
    )


def run_demo() -> dict[str, object]:
    conn = sqlite3.connect(":memory:")

    # Case A: Nullable column (matches Lean Theorem 1)
    conn.execute("CREATE TABLE candidates (x INTEGER NOT NULL) STRICT")
    conn.execute("CREATE TABLE blocked_nullable (y INTEGER) STRICT")
    conn.executemany("INSERT INTO candidates VALUES (?)", [(1,), (2,), (3,)])
    conn.executemany("INSERT INTO blocked_nullable VALUES (?)", [(2,), (None,)])

    not_in_nullable = conn.execute(
        "SELECT x FROM candidates WHERE x NOT IN (SELECT y FROM blocked_nullable) ORDER BY x"
    ).fetchall()
    not_exists_nullable = conn.execute(
        "SELECT x FROM candidates WHERE NOT EXISTS "
        "(SELECT 1 FROM blocked_nullable b WHERE b.y = candidates.x) ORDER BY x"
    ).fetchall()
    gate_nullable = schema_allows_not_in_to_not_exists(
        conn, "candidates", "x", "blocked_nullable", "y"
    )

    # Case B: NOT NULL STRICT schema-enforced column (matches Lean Theorem 2)
    conn.execute("CREATE TABLE blocked_strict (y INTEGER NOT NULL) STRICT")
    conn.executemany("INSERT INTO blocked_strict VALUES (?)", [(2,)])
    for bad_value in ("Admin", 1.5):
        try:
            conn.execute("INSERT INTO blocked_strict VALUES (?)", (bad_value,))
        except sqlite3.IntegrityError:
            pass
        else:
            raise AssertionError(f"Expected STRICT table to reject {bad_value!r}")

    not_in_strict = conn.execute(
        "SELECT x FROM candidates WHERE x NOT IN (SELECT y FROM blocked_strict) ORDER BY x"
    ).fetchall()
    not_exists_strict = conn.execute(
        "SELECT x FROM candidates WHERE NOT EXISTS "
        "(SELECT 1 FROM blocked_strict b WHERE b.y = candidates.x) ORDER BY x"
    ).fetchall()
    gate_strict = schema_allows_not_in_to_not_exists(
        conn, "candidates", "x", "blocked_strict", "y"
    )

    assert not_in_nullable == [], f"Expected empty set under NULL, got {not_in_nullable}"
    assert not_exists_nullable == [(1,), (3,)], f"Unexpected NOT EXISTS result: {not_exists_nullable}"
    assert not_in_nullable != not_exists_nullable
    assert not gate_nullable.allowed

    assert not_in_strict == not_exists_strict == [(1,), (3,)]
    assert gate_strict.allowed
    assert "not_in_rewrite_sound_when_not_null" in gate_strict.reason

    # Theorem 4 counterexample: session tenant 1, row belonging to tenant 2.
    leak_rows = [TenantRow(101, 2, 42)]
    or_gate = reject_or_injection(1, leak_rows, lambda _row: True)
    assert not or_gate.allowed
    assert rls_conjunction(1, leak_rows, lambda _row: True) == []
    conn.execute("CREATE TABLE docs (row_id INT, tenant_id INT, payload INT)")
    conn.execute("INSERT INTO docs VALUES (101, 2, 42)")
    conj = conn.execute(
        "SELECT row_id FROM docs WHERE tenant_id = 1 AND 1 = 1"
    ).fetchall()
    disj = conn.execute(
        "SELECT row_id FROM docs WHERE tenant_id = 1 OR 1 = 1"
    ).fetchall()
    assert conj == []
    assert disj == [(101,)]

    # Case C: NOT NULL text columns with mismatched collations (issue #2 counterexample).
    # `NOT IN` uses outer `docs_nocase.name` (NOCASE) and drops tenant 2's `'Admin'`.
    # `NOT EXISTS` with `b.name = d.name` uses inner `denylist.name` (BINARY) and leaks row 101.
    conn.execute(
        """
        CREATE TABLE docs_nocase (
            row_id INTEGER NOT NULL,
            tenant_id INTEGER NOT NULL,
            name TEXT NOT NULL COLLATE NOCASE
        )
        """
    )
    conn.execute("CREATE TABLE denylist (name TEXT NOT NULL COLLATE BINARY)")
    conn.executemany(
        "INSERT INTO docs_nocase VALUES (?, ?, ?)",
        [(1, 1, "alice"), (101, 2, "Admin")],
    )
    conn.execute("INSERT INTO denylist VALUES (?)", ("admin",))

    not_in_collation = conn.execute(
        "SELECT row_id, tenant_id, name FROM docs_nocase "
        "WHERE name NOT IN (SELECT name FROM denylist) ORDER BY row_id"
    ).fetchall()
    not_exists_collation = conn.execute(
        "SELECT row_id, tenant_id, name FROM docs_nocase d "
        "WHERE NOT EXISTS (SELECT 1 FROM denylist b WHERE b.name = d.name) ORDER BY row_id"
    ).fetchall()
    gate_collation_mismatch = schema_allows_not_in_to_not_exists(
        conn, "docs_nocase", "name", "denylist", "name"
    )
    assert not_in_collation == [(1, 1, "alice")]
    assert not_exists_collation == [(1, 1, "alice"), (101, 2, "Admin")]
    assert not_in_collation != not_exists_collation
    assert not gate_collation_mismatch.allowed
    assert "NOCASE" in gate_collation_mismatch.reason
    assert "BINARY" in gate_collation_mismatch.reason

    # Case D: Matching COLLATE NOCASE on both NOT NULL text columns.
    conn.execute("CREATE TABLE denylist_nocase (name TEXT NOT NULL COLLATE NOCASE)")
    conn.execute("INSERT INTO denylist_nocase VALUES (?)", ("admin",))
    not_in_nocase_match = conn.execute(
        "SELECT row_id, tenant_id, name FROM docs_nocase "
        "WHERE name NOT IN (SELECT name FROM denylist_nocase) ORDER BY row_id"
    ).fetchall()
    not_exists_nocase_match = conn.execute(
        "SELECT row_id, tenant_id, name FROM docs_nocase d "
        "WHERE NOT EXISTS (SELECT 1 FROM denylist_nocase b WHERE b.name = d.name) ORDER BY row_id"
    ).fetchall()
    gate_collation_match = schema_allows_not_in_to_not_exists(
        conn, "docs_nocase", "name", "denylist_nocase", "name"
    )
    assert not_in_nocase_match == not_exists_nocase_match == [(1, 1, "alice")]
    assert not gate_collation_match.allowed
    assert "proved rewrite is for non-null integers" in gate_collation_match.reason
    assert "Theorem 2" not in gate_collation_match.reason

    # Case-insensitive column lookup and identifier validation.
    matched_text = schema_allows_not_in_to_not_exists(
        conn, "docs_nocase", "NAME", "denylist_nocase", "NAME"
    )
    assert not matched_text.allowed
    assert "proved rewrite is for non-null integers" in matched_text.reason
    assert not schema_allows_not_in_to_not_exists(
        conn, "docs_nocase", "NAME", "denylist", "NAME"
    ).allowed
    assert not schema_allows_not_in_to_not_exists(
        conn, "docs_nocase", "missing_col", "denylist", "name"
    ).allowed
    try:
        schema_allows_not_in_to_not_exists(
            conn, "docs_nocase", "name", "denylist; DROP TABLE docs_nocase", "name"
        )
    except ValueError:
        pass
    else:
        raise AssertionError("Expected ValueError for invalid SQL identifier")

    # Unresolvable collation must fail closed.
    conn.create_collation("tmp_coll", lambda a, b: (a > b) - (a < b))
    conn.execute("CREATE TABLE custom_coll (name TEXT NOT NULL COLLATE tmp_coll)")
    conn.create_collation("tmp_coll", None)
    gate_unresolvable = schema_allows_not_in_to_not_exists(
        conn, "docs_nocase", "name", "custom_coll", "name"
    )
    assert not gate_unresolvable.allowed
    assert "collation" in gate_unresolvable.reason.lower()

    # REAL is not the integer theorem, even when the column is NOT NULL.
    conn.execute("CREATE TABLE magnitudes (y REAL NOT NULL)")
    gate_real = schema_allows_not_in_to_not_exists(
        conn, "candidates", "x", "magnitudes", "y"
    )
    assert not gate_real.allowed
    assert "proved rewrite is for non-null integers" in gate_real.reason

    # Non-STRICT INTEGER NOT NULL still allows TEXT and REAL values, so it fails closed.
    conn.execute("CREATE TABLE blocked_loose (y INTEGER NOT NULL)")
    conn.executemany("INSERT INTO blocked_loose VALUES (?)", [("Admin",), (1.5,)])
    assert conn.execute("SELECT typeof(y) FROM blocked_loose ORDER BY rowid").fetchall() == [
        ("text",),
        ("real",),
    ]
    gate_loose = schema_allows_not_in_to_not_exists(
        conn, "candidates", "x", "blocked_loose", "y"
    )
    assert not gate_loose.allowed
    assert "STRICT" in gate_loose.reason
    assert "Theorem 2" not in gate_loose.reason

    return {
        "nullable_not_in": not_in_nullable,
        "nullable_not_exists": not_exists_nullable,
        "gate_nullable": gate_nullable,
        "strict_not_in": not_in_strict,
        "strict_not_exists": not_exists_strict,
        "gate_strict": gate_strict,
        "collation_mismatch_not_in": not_in_collation,
        "collation_mismatch_not_exists": not_exists_collation,
        "gate_collation_mismatch": gate_collation_mismatch,
        "collation_match_not_in": not_in_nocase_match,
        "collation_match_not_exists": not_exists_nocase_match,
        "gate_collation_match": gate_collation_match,
    }


if __name__ == "__main__":
    res = run_demo()
    print("Case A (nullable column):")
    print("  NOT IN result:    ", res["nullable_not_in"])
    print("  NOT EXISTS result:", res["nullable_not_exists"])
    print("  Schema gate:      ", res["gate_nullable"])
    print("Case B (NOT NULL schema constraint):")
    print("  NOT IN result:    ", res["strict_not_in"])
    print("  NOT EXISTS result:", res["strict_not_exists"])
    print("  Schema gate:      ", res["gate_strict"])
    print("Case C (mismatched collations on NOT NULL text columns):")
    print("  NOT IN result:    ", res["collation_mismatch_not_in"])
    print("  NOT EXISTS result:", res["collation_mismatch_not_exists"])
    print("  Schema gate:      ", res["gate_collation_mismatch"])
    print("Case D (matching COLLATE NOCASE on NOT NULL text columns):")
    print("  NOT IN result:    ", res["collation_match_not_in"])
    print("  NOT EXISTS result:", res["collation_match_not_exists"])
    print("  Schema gate:      ", res["gate_collation_match"])
    print("All assertions passed.")
