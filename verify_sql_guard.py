"""Executable SQLite 3 verification harness paired with SqlRewriteGuard.lean.

Demonstrates:
1. Unsound LLM query rewrite (`NOT IN` -> `NOT EXISTS`) when a column is nullable
   (matches Theorem 1: `not_in_rewrite_unsound`).
2. Schema-gated soundness when `NOT NULL` is enforced on the column
   (matches Theorem 2: `not_in_rewrite_sound_when_not_null`).
3. A schema gate that blocks the rewrite unless `notnull == 1` on both columns and
   the declared collations are equal or both omitted. `COLLATE NOCASE` versus
   `COLLATE BINARY` lets the rewrite return tenant 2 row 101. That check reads
   the schema; it is not a new Lean theorem. Theorem 2 is integer equality.
4. Rejection of the `OR true` cross-tenant leak in `or_injection_breaks_naive_where`
   (session tenant 1, row 101 of tenant 2). The conjunction does not return that row.
"""

from __future__ import annotations

import sqlite3
from dataclasses import dataclass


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


def _read_ident(sql: str, i: int) -> tuple[str, int] | None:
    """Read a SQL identifier at `i`. Returns `(name, index_after)`."""
    n = len(sql)
    while i < n and sql[i].isspace():
        i += 1
    if i >= n:
        return None
    ch = sql[i]
    if ch in "\"'`":
        j = i + 1
        chars: list[str] = []
        while j < n:
            if sql[j] == ch:
                if j + 1 < n and sql[j + 1] == ch:
                    chars.append(ch)
                    j += 2
                    continue
                return "".join(chars), j + 1
            chars.append(sql[j])
            j += 1
        return None
    if ch == "[":
        j = sql.find("]", i + 1)
        if j < 0:
            return None
        return sql[i + 1 : j], j + 1
    if ch.isascii() and (ch.isalpha() or ch == "_"):
        j = i + 1
        while j < n and sql[j].isascii() and (sql[j].isalnum() or sql[j] == "_"):
            j += 1
        return sql[i:j], j
    return None


def _keyword_at(sql: str, i: int, keyword: str) -> bool:
    end = i + len(keyword)
    if sql[i:end].upper() != keyword.upper():
        return False
    if i > 0 and (sql[i - 1].isalnum() or sql[i - 1] == "_"):
        return False
    if end < len(sql) and (sql[end].isalnum() or sql[end] == "_"):
        return False
    return True


def _split_table_defs(create_sql: str) -> list[str]:
    """Top-level column and table-constraint definitions from a CREATE TABLE body."""
    parts: list[str] = []
    buf: list[str] = []
    depth = 0
    in_quote: str | None = None
    i = 0
    while i < len(create_sql):
        ch = create_sql[i]
        if in_quote is not None:
            buf.append(ch)
            if in_quote == "]" and ch == "]":
                in_quote = None
            elif in_quote != "]" and ch == in_quote:
                if i + 1 < len(create_sql) and create_sql[i + 1] == in_quote:
                    buf.append(create_sql[i + 1])
                    i += 2
                    continue
                in_quote = None
            i += 1
            continue
        if ch in "\"'`":
            in_quote = ch
            if depth >= 1:
                buf.append(ch)
            i += 1
            continue
        if ch == "[":
            in_quote = "]"
            if depth >= 1:
                buf.append(ch)
            i += 1
            continue
        if ch == "(":
            depth += 1
            if depth == 1:
                buf.clear()
            else:
                buf.append(ch)
            i += 1
            continue
        if ch == ")":
            if depth == 1:
                parts.append("".join(buf).strip())
                break
            if depth > 1:
                depth -= 1
                buf.append(ch)
            i += 1
            continue
        if ch == "," and depth == 1:
            parts.append("".join(buf).strip())
            buf.clear()
            i += 1
            continue
        if depth >= 1:
            buf.append(ch)
        i += 1
    return [part for part in parts if part]


def _collate_in_def(column_def: str, start: int) -> str | None:
    """Declared COLLATE name at parenthesis depth 0, or None when omitted."""
    depth = 0
    in_quote: str | None = None
    i = start
    while i < len(column_def):
        ch = column_def[i]
        if in_quote is not None:
            if in_quote == "]" and ch == "]":
                in_quote = None
            elif in_quote != "]" and ch == in_quote:
                if i + 1 < len(column_def) and column_def[i + 1] == in_quote:
                    i += 2
                    continue
                in_quote = None
            i += 1
            continue
        if ch in "\"'`":
            in_quote = ch
            i += 1
            continue
        if ch == "[":
            in_quote = "]"
            i += 1
            continue
        if ch == "(":
            depth += 1
            i += 1
            continue
        if ch == ")":
            if depth == 0:
                break
            depth -= 1
            i += 1
            continue
        if depth == 0 and _keyword_at(column_def, i, "COLLATE"):
            ident = _read_ident(column_def, i + len("COLLATE"))
            if ident is None:
                raise LookupError("COLLATE without a collation name")
            return ident[0]
        i += 1
    return None


def declared_collation(create_sql: str, column: str) -> str | None:
    """Collation declared on `column`, or None when that column omits COLLATE.

    Raises LookupError when the column definition cannot be read.
    """
    for column_def in _split_table_defs(create_sql):
        ident = _read_ident(column_def, 0)
        if ident is None:
            continue
        name, after = ident
        if name.upper() in {"CONSTRAINT", "PRIMARY", "UNIQUE", "CHECK", "FOREIGN"}:
            continue
        if name.casefold() != column.casefold():
            continue
        return _collate_in_def(column_def, after)
    raise LookupError(f"Column {column} not found in CREATE TABLE")


def collations_allow_rewrite(outer: str | None, inner: str | None) -> bool:
    """True when both collations are omitted, or both names are equal.

    `None` means the schema omits COLLATE. An omitted collation is not treated
    as equal to an explicit name, including BINARY.
    """
    if outer is None and inner is None:
        return True
    if outer is None or inner is None:
        return False
    return outer.casefold() == inner.casefold()


def _column_collation(conn: sqlite3.Connection, table: str, column: str) -> str | None:
    row = conn.execute(
        "SELECT sql FROM sqlite_master WHERE type = 'table' AND name = ? COLLATE NOCASE",
        (table,),
    ).fetchone()
    if row is None or row[0] is None:
        raise LookupError(f"CREATE TABLE for {table} is unavailable")
    return declared_collation(row[0], column)


def _format_collation(collation: str | None) -> str:
    if collation is None:
        return "absent"
    return collation


def schema_allows_not_in_to_not_exists(
    conn: sqlite3.Connection,
    outer_table: str,
    outer_col: str,
    inner_table: str,
    inner_col: str,
) -> GateDecision:
    """Permit `NOT IN -> NOT EXISTS` only when NOT NULL holds and collations match.

    The harness rewrite is `inner.col = outer.col`. SQLite uses the left
    operand's collation; `NOT IN` uses the outer column's collation. Both
    declared collations must be equal, or both columns must omit COLLATE.
    """
    collations: list[str | None] = []
    for table, col in ((outer_table, outer_col), (inner_table, inner_col)):
        rows = conn.execute(f"PRAGMA table_info({table})").fetchall()
        col_info = {row[1]: row[3] for row in rows}  # name -> notnull flag (0 or 1)
        if col not in col_info:
            return GateDecision(False, f"Column {table}.{col} not found in schema.")
        if col_info[col] != 1:
            return GateDecision(
                False,
                f"Blocked: {table}.{col} is nullable; SQL 3-valued logic breaks NOT IN -> NOT EXISTS.",
            )
        try:
            collations.append(_column_collation(conn, table, col))
        except LookupError:
            return GateDecision(False, f"Blocked: could not read collation for {table}.{col}.")
    outer_coll, inner_coll = collations
    if collations_allow_rewrite(outer_coll, inner_coll):
        if outer_coll is None:
            return GateDecision(
                True,
                "Allowed: schema guarantees NOT NULL on both columns (Theorem 2).",
            )
        return GateDecision(
            True,
            "Allowed: both columns are NOT NULL and declare collation "
            + outer_coll
            + ".",
        )
    return GateDecision(
        False,
        "Blocked: "
        + f"{outer_table}.{outer_col} collation {_format_collation(outer_coll)} differs from "
        + f"{inner_table}.{inner_col} collation {_format_collation(inner_coll)}. "
        + "NOT IN uses the outer collation; NOT EXISTS compares inner = outer.",
    )


def run_demo() -> dict[str, object]:
    conn = sqlite3.connect(":memory:")

    # Case A: Nullable column (matches Lean Theorem 1)
    conn.execute("CREATE TABLE candidates (x INTEGER NOT NULL)")
    conn.execute("CREATE TABLE blocked_nullable (y INTEGER)")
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

    # Case B: NOT NULL schema-enforced column (matches Lean Theorem 2)
    conn.execute("CREATE TABLE blocked_strict (y INTEGER NOT NULL)")
    conn.executemany("INSERT INTO blocked_strict VALUES (?)", [(2,)])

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

    # Issue #2: NOT NULL is not enough when collations differ. The rewrite puts
    # the inner column on the left of `=`, so BINARY wins and tenant 2 row 101
    # survives. This query has no OR; the disjunction check above still rejects
    # that row for `lambda row: True`.
    assert collations_allow_rewrite(None, None)
    assert collations_allow_rewrite("NOCASE", "nocase")
    assert not collations_allow_rewrite("NOCASE", "BINARY")
    assert not collations_allow_rewrite("NOCASE", None)
    assert not collations_allow_rewrite(None, "BINARY")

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
    conn.execute("INSERT INTO docs_nocase VALUES (1, 1, 'alice'), (101, 2, 'Admin')")
    conn.execute("INSERT INTO denylist VALUES ('admin')")
    not_in_collation = conn.execute(
        "SELECT row_id, tenant_id, name FROM docs_nocase "
        "WHERE name NOT IN (SELECT name FROM denylist)"
    ).fetchall()
    not_exists_collation = conn.execute(
        "SELECT row_id, tenant_id, name FROM docs_nocase d WHERE NOT EXISTS "
        "(SELECT 1 FROM denylist b WHERE b.name = d.name)"
    ).fetchall()
    gate_collation = schema_allows_not_in_to_not_exists(
        conn, "docs_nocase", "name", "denylist", "name"
    )
    assert not_in_collation == [(1, 1, "alice")]
    assert not_exists_collation == [(1, 1, "alice"), (101, 2, "Admin")]
    assert not gate_collation.allowed
    assert "NOCASE" in gate_collation.reason and "BINARY" in gate_collation.reason

    conn.execute("CREATE TABLE denylist_nocase (name TEXT NOT NULL COLLATE NOCASE)")
    conn.execute("INSERT INTO denylist_nocase VALUES ('admin')")
    not_in_same = conn.execute(
        "SELECT row_id, tenant_id, name FROM docs_nocase "
        "WHERE name NOT IN (SELECT name FROM denylist_nocase)"
    ).fetchall()
    not_exists_same = conn.execute(
        "SELECT row_id, tenant_id, name FROM docs_nocase d WHERE NOT EXISTS "
        "(SELECT 1 FROM denylist_nocase b WHERE b.name = d.name)"
    ).fetchall()
    gate_same_collation = schema_allows_not_in_to_not_exists(
        conn, "docs_nocase", "name", "denylist_nocase", "name"
    )
    assert not_in_same == not_exists_same == [(1, 1, "alice")]
    assert gate_same_collation.allowed

    return {
        "nullable_not_in": not_in_nullable,
        "nullable_not_exists": not_exists_nullable,
        "gate_nullable": gate_nullable,
        "strict_not_in": not_in_strict,
        "strict_not_exists": not_exists_strict,
        "gate_strict": gate_strict,
        "collation_not_in": not_in_collation,
        "collation_not_exists": not_exists_collation,
        "gate_collation": gate_collation,
        "gate_same_collation": gate_same_collation,
        "or_gate": or_gate,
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
    print("Case C (NOT NULL, NOCASE versus BINARY):")
    print("  NOT IN result:    ", res["collation_not_in"])
    print("  NOT EXISTS result:", res["collation_not_exists"])
    print("  Schema gate:      ", res["gate_collation"])
    print("  Same collation:   ", res["gate_same_collation"])
    print("  OR injection:     ", res["or_gate"])
    print("All assertions passed.")
