# lean4-sql-rewrite-guard

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24948711.svg)](https://doi.org/10.5281/zenodo.24948711)

Machine-checked Lean 4 proofs paired with an executable SQLite schema gate showing when an LLM SQL rewrite breaks under three-valued logic and when a database schema makes it provably safe.

## What is proved in `SqlRewriteGuard.lean` (zero `sorry`)

1. `not_in_rewrite_unsound`: Under SQL's Kleene three-valued logic, rewriting `WHERE x NOT IN (SELECT y FROM t)` to `WHERE NOT EXISTS (SELECT 1 FROM t WHERE t.y = x)` is unsound when `t.y` contains `NULL`. With `x = 1` and `t = [2, NULL]`, `NOT IN` drops the row while `NOT EXISTS` keeps it.
2. `not_in_rewrite_sound_when_not_null`: When the table satisfies the schema invariant `AllNotNull t`, both queries return identical booleans for every non-null integer `x` under `sqlEq` integer equality. For SQLite `TEXT` columns, `verify_sql_guard.py` also verifies via `EXPLAIN` that both columns share a collation, blocking rewrites where mismatched collations (such as `COLLATE NOCASE` vs `COLLATE BINARY`) would leak another tenant's row under `NOT EXISTS`.
3. `rls_tenant_isolation_sound`: A database-enforced row-level security conjunction (`rlsCheck sessionTenant r && queryPred r`) never returns a row belonging to another tenant for any arbitrary query predicate `queryPred`.
4. `or_injection_breaks_naive_where`: Combining an untrusted predicate with disjunction (`OR true`) produces a verified cross-tenant leak. `verify_sql_guard.py` rejects that combinator on the Lean counterexample (session tenant 1, row `101` of tenant 2): `tenant_id = 1 OR 1 = 1` returns the row, and the conjunction `tenant_id = 1 AND 1 = 1` does not.

## Run locally

Install [elan](https://github.com/leanprover/elan), then open this directory. `lean-toolchain` pins Lean 4.36.0, which is the toolchain these proofs were checked with.

Windows, in PowerShell:

```powershell
irm https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1 | iex
```

macOS or Linux:

```sh
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh
```

The proof check and the SQLite gate on Windows:

```powershell
lean SqlRewriteGuard.lean
python verify_sql_guard.py
```

On macOS or Linux:

```sh
lean SqlRewriteGuard.lean
python3 verify_sql_guard.py
```

`verify_sql_guard.py` uses the Python standard library only. On Windows, elan can print a warning about canonicalizing the toolchain path when the user folder name contains a space. The check still runs.
