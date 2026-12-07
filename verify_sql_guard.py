"""Executable SQLite 3 verification harness paired with SqlRewriteGuard.lean.

Demonstrates:
1. Unsound LLM query rewrite (`NOT IN` -> `NOT EXISTS`) when a column is nullable
   (matches Theorem 1: `not_in_rewrite_unsound`).
2. Schema-gated soundness when `NOT NULL` is enforced on the column
   (matches Theorem 2: `not_in_rewrite_sound_when_not_null`).
3. A minimal schema gate that inspects `PRAGMA table_info(...)` and blocks the rewrite
   unless `notnull == 1` on both columns.
"""

from __future__ import annotations

import sqlite3
from dataclasses import dataclass


@dataclass(frozen=True)
class GateDecision:
    allowed: bool
    reason: str


def schema_allows_not_in_to_not_exists(
    conn: sqlite3.Connection,
    outer_table: str,
    outer_col: str,
    inner_table: str,
    inner_col: str,
) -> GateDecision:
    """Permit `NOT IN -> NOT EXISTS` only when schema enforces NOT NULL on both columns."""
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
    return GateDecision(True, "Allowed: schema guarantees NOT NULL on both columns (Theorem 2).")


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

    return {
        "nullable_not_in": not_in_nullable,
        "nullable_not_exists": not_exists_nullable,
        "gate_nullable": gate_nullable,
        "strict_not_in": not_in_strict,
        "strict_not_exists": not_exists_strict,
        "gate_strict": gate_strict,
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
    print("All assertions passed.")
