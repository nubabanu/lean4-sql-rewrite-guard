# lean4-sql-rewrite-guard

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24948711.svg)](https://doi.org/10.5281/zenodo.24948711)

Machine-checked Lean 4 proofs paired with an executable SQLite schema gate showing when an LLM SQL rewrite breaks under three-valued logic and when a database schema makes it provably safe.

## What is proved in `SqlRewriteGuard.lean` (zero `sorry`)

1. `not_in_rewrite_unsound`: Under SQL's Kleene three-valued logic, rewriting `WHERE x NOT IN (SELECT y FROM t)` to `WHERE NOT EXISTS (SELECT 1 FROM t WHERE t.y = x)` is unsound when `t.y` contains `NULL`. With `x = 1` and `t = [2, NULL]`, `NOT IN` drops the row while `NOT EXISTS` keeps it.
2. `not_in_rewrite_sound_when_not_null`: When the table satisfies the schema invariant `AllNotNull t`, both queries return identical booleans for every non-null `x`.
3. `rls_tenant_isolation_sound`: A database-enforced row-level security conjunction (`rlsCheck sessionTenant r && queryPred r`) never returns a row belonging to another tenant for any arbitrary query predicate `queryPred`.
4. `or_injection_breaks_naive_where`: Combining an untrusted predicate with disjunction (`OR true`) produces a verified cross-tenant leak. `verify_sql_guard.py` rejects that combinator on the Lean counterexample (session tenant 1, row `101` of tenant 2): `tenant_id = 1 OR 1 = 1` returns the row, and the conjunction `tenant_id = 1 AND 1 = 1` does not.

`verify_sql_guard.py` allows `NOT IN` rewritten to `NOT EXISTS` only when both columns are `NOT NULL` and their declared collations are equal or both omit `COLLATE`. Theorem 2 is integer equality under `AllNotNull`. On `docs_nocase.name COLLATE NOCASE` and `denylist.name COLLATE BINARY`, `name NOT IN (SELECT name FROM denylist)` returns only `(1, 1, 'alice')`, and `NOT EXISTS (SELECT 1 FROM denylist b WHERE b.name = d.name)` also returns tenant 2 row `101`. The gate rejects that rewrite. Both columns `COLLATE NOCASE` still match, and the OR-injection rejection still blocks row `101`.

## Run locally

```powershell
lean SqlRewriteGuard.lean
uv run python verify_sql_guard.py
```
