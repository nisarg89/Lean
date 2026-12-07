import ArithmeticPrograms.RAM.SparseFixedArrayCapacity
import Lax808846Proofs.Bounds

/-!
# Bounded expression evaluation under larger physical arrays

`SparseArrayExtension small large` means every array in `large`
begins with the corresponding `small` array, while scalar registers
and tapes coincide. A program already proved safe for the smaller
arrays reads the same words when its arrays have unused suffixes.
This is the first half of lifting exact-size factoradic certificates
to one fixed maximum-capacity physical allocation.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp

/-- Every physical array extends an exact logical-prefix array. -/
def SparseArrayExtension (small large : Env) : Prop :=
  small.vars = large.vars ∧
  small.inp = large.inp ∧
  small.out = large.out ∧
  ∀ a : String, ∃ suffix : List ℕ,
    large.arrs a = small.arrs a ++ suffix

/-- Array extension is preserved by the same scalar assignment. -/
theorem sparseArrayExtension_setVar
    (small large : Env) (h : SparseArrayExtension small large)
    (x : String) (v : ℕ) :
    SparseArrayExtension
      (small.setVar x v) (large.setVar x v) := by
  rcases h with ⟨hvars, hinp, hout, harr⟩
  refine ⟨by simp [Env.setVar, hvars],
    by simpa [Env.setVar] using hinp,
    by simpa [Env.setVar] using hout, ?_⟩
  intro a
  obtain ⟨suffix, heq⟩ := harr a
  exact ⟨suffix, by simpa [Env.setVar] using heq⟩

/-- A write within the old logical extent preserves the same unused
physical suffix after updating both arrays. -/
theorem sparseArrayExtension_setArr
    (small large : Env) (h : SparseArrayExtension small large)
    (a : String) (i v : ℕ)
    (hi : i < (small.arrs a).length) :
    SparseArrayExtension
      (small.setArr a i v) (large.setArr a i v) := by
  rcases h with ⟨hvars, hinp, hout, harr⟩
  refine ⟨by simpa [Env.setArr] using hvars,
    by simpa [Env.setArr] using hinp,
    by simpa [Env.setArr] using hout, ?_⟩
  intro b
  obtain ⟨suffix, heq⟩ := harr b
  by_cases hba : b = a
  · subst b
    refine ⟨suffix, ?_⟩
    simp [Env.setArr, heq, List.set_append_left, hi]
  · exact ⟨suffix, by simpa [Env.setArr, hba] using heq⟩

/-- A bounded expression that succeeds on exact logical arrays has
the same value on arrays with unused suffixes. -/
theorem sparseExpr_evalB_extension
    (B : ℕ) (small large : Env)
    (h : SparseArrayExtension small large)
    (e : Expr) (v : ℕ)
    (he : e.evalB B small = some v) :
    e.evalB B large = some v := by
  induction e generalizing v with
  | lit n =>
      exact he
  | var x =>
      simpa [Expr.evalB, h.1] using he
  | get a idx ih =>
      simp only [Expr.evalB, Option.bind_eq_some_iff] at he ⊢
      obtain ⟨i, hi, v', hv', hfit⟩ := he
      have hiLarge := ih i hi
      obtain ⟨suffix, harr⟩ := h.2.2.2 a
      have hindex : i < (small.arrs a).length := by
        by_contra hnot
        have hnone : (small.arrs a)[i]? = none := by
          simp [Nat.le_of_not_gt hnot]
        rw [hnone] at hv'
        simp at hv'
      have hget : (large.arrs a)[i]? =
          (small.arrs a)[i]? := by
        rw [harr]
        exact List.getElem?_append_left hindex
      refine ⟨i, hiLarge, v', ?_, hfit⟩
      simpa only [hget] using hv'
  | bin op lhs rhs ihL ihR =>
      simp only [Expr.evalB, Option.bind_eq_some_iff] at he ⊢
      obtain ⟨m, hm, n, hn, hfit⟩ := he
      exact ⟨m, ihL m hm, n, ihR n hn, hfit⟩

/-- The same successful conditional branch is taken after increasing
physical array capacities. -/
theorem sparseCond_evalB_extension
    (B : ℕ) (small large : Env)
    (h : SparseArrayExtension small large)
    (guard : Cond) (value : Bool)
    (hg : guard.evalB B small = some value) :
    guard.evalB B large = some value := by
  cases guard with
  | eq lhs rhs =>
      simp only [Cond.evalB, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hg ⊢
      obtain ⟨m, hm, n, hn, hv⟩ := hg
      exact ⟨m, sparseExpr_evalB_extension B small large h
        lhs m hm, n,
        sparseExpr_evalB_extension B small large h rhs n hn, hv⟩
  | lt lhs rhs =>
      simp only [Cond.evalB, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hg ⊢
      obtain ⟨m, hm, n, hn, hv⟩ := hg
      exact ⟨m, sparseExpr_evalB_extension B small large h
        lhs m hm, n,
        sparseExpr_evalB_extension B small large h rhs n hn, hv⟩

end FairDivision.FE
