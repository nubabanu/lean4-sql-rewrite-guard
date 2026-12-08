/-
  SqlRewriteGuard.lean
  Machine-checked proofs in Lean 4 (zero sorry) for:
  1. Unsoundness of rewriting `x NOT IN (SELECT y FROM t)` to `NOT EXISTS (SELECT 1 FROM t WHERE y = x)`
     under SQL's Kleene 3-valued logic when `t.y` is nullable.
  2. Constructive soundness of the same rewrite when schema enforcement guarantees `NOT NULL`.
  3. Non-interference of PostgreSQL-style Row-Level Security (RLS) conjunction under arbitrary
     LLM-generated query predicates, contrasted with disjunction injection.
-/

namespace SqlRewriteGuard

/-- SQL Kleene three-valued logic. -/
inductive Val3 where
  | vTrue
  | vFalse
  | vNull
  deriving DecidableEq, Repr

/-- SQL `WHERE` clause filter semantics: only `TRUE` passes; `FALSE` and `UNKNOWN (NULL)` drop the row. -/
def wherePasses : Val3 → Bool
  | Val3.vTrue  => true
  | Val3.vFalse => false
  | Val3.vNull  => false

/-- SQL `=` under NULL propagation. -/
def sqlEq (a b : Option Int) : Val3 :=
  match a, b with
  | some x, some y => if x == y then Val3.vTrue else Val3.vFalse
  | _, _           => Val3.vNull

/-- SQL `<>` under NULL propagation. -/
def sqlNeq (a b : Option Int) : Val3 :=
  match a, b with
  | some x, some y => if x != y then Val3.vTrue else Val3.vFalse
  | _, _           => Val3.vNull

/-- Kleene three-valued `AND`. -/
def and3 : Val3 → Val3 → Val3
  | Val3.vFalse, _          => Val3.vFalse
  | _, Val3.vFalse          => Val3.vFalse
  | Val3.vTrue, Val3.vTrue  => Val3.vTrue
  | _, _                    => Val3.vNull

/--
  SQL semantics of `x NOT IN (SELECT y FROM t)`:
  Equivalent to the Kleene conjunction `AND_{y in t} (x <> y)`.
  Returns `vTrue` on an empty table, `vFalse` if any `y` equals `x`,
  and `vNull` if no `y` equals `x` but at least one `y` (or `x`) is `NULL`.
-/
def sqlNotIn (x : Option Int) : List (Option Int) → Val3
  | []      => Val3.vTrue
  | y :: ys => and3 (sqlNeq x y) (sqlNotIn x ys)

/--
  SQL semantics of `NOT EXISTS (SELECT 1 FROM t WHERE y = x)`:
  A row `y` matches the inner `WHERE` iff `wherePasses (sqlEq y x) = true`.
  `NOT EXISTS` returns `true` iff no row in `t` matches.
-/
def sqlNotExists (x : Option Int) : List (Option Int) → Bool
  | []      => true
  | y :: ys => !(wherePasses (sqlEq y x)) && sqlNotExists x ys

/-- Schema-level `NOT NULL` column invariant. -/
def AllNotNull : List (Option Int) → Prop
  | []      => True
  | y :: ys => y.isSome = true ∧ AllNotNull ys

/--
  Theorem 1 (Counterexample):
  Rewriting `WHERE x NOT IN (SELECT y FROM t)` to `WHERE NOT EXISTS (SELECT 1 FROM t WHERE y = x)`
  is UNSOUND in general when `t.y` can contain NULL.
  With `x = 1` and `t = [2, NULL]`, `NOT IN` drops the row while `NOT EXISTS` keeps it.
-/
theorem not_in_rewrite_unsound :
    ∃ (x : Int) (t : List (Option Int)),
      wherePasses (sqlNotIn (some x) t) ≠ sqlNotExists (some x) t := by
  refine ⟨1, [some 2, none], ?_⟩
  decide

/-- Helper: `wherePasses (and3 a b) = (wherePasses a && wherePasses b)`. -/
theorem wherePasses_and3 (a b : Val3) :
    wherePasses (and3 a b) = (wherePasses a && wherePasses b) := by
  cases a <;> cases b <;> rfl

/-- Helper: For two non-null integers, `wherePasses (sqlNeq (some x) (some y)) = !(wherePasses (sqlEq (some y) (some x)))`. -/
theorem neq_iff_not_eq_some (x y : Int) :
    wherePasses (sqlNeq (some x) (some y)) = !(wherePasses (sqlEq (some y) (some x))) := by
  unfold sqlNeq sqlEq wherePasses
  by_cases h : x = y
  · subst h
    simp
  · have hxy : (x != y) = true := by
      simp [bne, h]
    have hyx : (y == x) = false := by
      have h' : y ≠ x := fun eq => h eq.symm
      simp [beq_eq_false_iff_ne, h']
    simp [hxy, hyx]

/--
  Theorem 2 (Schema-Gated Soundness for Integer Equality):
  If the table column satisfies `NOT NULL` (`AllNotNull t`), then for every non-null integer `x`
  under `sqlEq` integer equality, `WHERE x NOT IN (SELECT y FROM t)` and
  `WHERE NOT EXISTS (SELECT 1 FROM t WHERE y = x)` are provably equivalent.
  This proof is only for non-null `Int` values. It does not cover SQLite `TEXT`
  or any other affinity, because `y = x` and `x NOT IN (...)` can inherit different
  collations. `verify_sql_guard.py` permits the rewrite only for non-null integer
  columns in `STRICT` tables and fails closed on non-`STRICT` tables, `TEXT`, and
  every other non-integer affinity.
-/
theorem not_in_rewrite_sound_when_not_null (x : Int) (t : List (Option Int)) (hnn : AllNotNull t) :
    wherePasses (sqlNotIn (some x) t) = sqlNotExists (some x) t := by
  induction t with
  | nil =>
    rfl
  | cons y ys ih =>
    cases y with
    | none =>
      simp [AllNotNull] at hnn
    | some v =>
      rcases hnn with ⟨_, hys⟩
      simp only [sqlNotIn, sqlNotExists, wherePasses_and3]
      rw [neq_iff_not_eq_some x v, ih hys]

/-- Minimal row model for PostgreSQL Row-Level Security (RLS) isolation proofs. -/
structure Row where
  rowId    : Nat
  tenantId : Nat
  payload  : Int
  deriving DecidableEq, Repr

/-- Database-enforced RLS predicate: row must belong to the active session tenant. -/
def rlsCheck (sessionTenant : Nat) (r : Row) : Bool :=
  r.tenantId == sessionTenant

/--
  Theorem 3 (RLS Conjunction Non-Interference):
  When the database enforces `rlsCheck sessionTenant r && queryPred r`,
  NO arbitrary user/LLM query predicate `queryPred` can ever return a row
  from another tenant.
-/
theorem rls_tenant_isolation_sound
    (sessionTenant : Nat) (queryPred : Row → Bool) (rows : List Row) :
    ∀ r ∈ rows.filter (fun row => rlsCheck sessionTenant row && queryPred row),
      r.tenantId = sessionTenant := by
  intro r hr
  have hmem := List.mem_filter.mp hr
  have hpred : (rlsCheck sessionTenant r && queryPred r) = true := hmem.2
  have hrls : rlsCheck sessionTenant r = true := (Bool.and_eq_true _ _ |>.mp hpred).1
  unfold rlsCheck at hrls
  exact beq_iff_eq.mp hrls

/--
  Theorem 4 (Why ORM/Prompt String Concatenation Breaks Isolation):
  If an untrusted predicate is combined via disjunction (`|| true`, e.g., `OR 1=1`),
  there exists a database state with a cross-tenant leak.
-/
theorem or_injection_breaks_naive_where :
    ∃ (sessionTenant : Nat) (rows : List Row) (r : Row),
      r ∈ rows.filter (fun row => rlsCheck sessionTenant row || true) ∧
      r.tenantId ≠ sessionTenant := by
  refine ⟨1, [⟨101, 2, 42⟩], ⟨101, 2, 42⟩, ?_, ?_⟩
  · decide
  · decide

end SqlRewriteGuard
