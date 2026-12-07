import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Small feasible steps in a finite nonnegative orthant

A tangent direction that is nonnegative on zero coordinates stays inside the
orthant after one sufficiently small positive step. This finite lemma is the
geometric input to the divisible positive-dual alternative.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A finite nonnegative vector admits a small positive step along any
direction that is nonnegative at its zero coordinates. -/
theorem exists_positive_orthant_step {ι : Type*} [Fintype ι]
    (x d : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hd_zero : ∀ i, x i = 0 → 0 ≤ d i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 ≤ x i + ε * d i := by
  classical
  have hlocal (i : ι) :
      ∃ δ : ℝ, 0 < δ ∧
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → 0 ≤ x i + ε * d i := by
    by_cases hd : 0 ≤ d i
    · refine ⟨1, by norm_num, ?_⟩
      intro ε hε _
      exact add_nonneg (hx i) (mul_nonneg hε hd)
    · have hdneg : d i < 0 := lt_of_not_ge hd
      have hxpos : 0 < x i := by
        rcases (hx i).eq_or_lt with hxzero | hxpositive
        · exact False.elim ((not_le_of_gt hdneg) (hd_zero i hxzero.symm))
        · exact hxpositive
      have hden : 0 < -d i := neg_pos.mpr hdneg
      refine ⟨x i / (-d i), div_pos hxpos hden, ?_⟩
      intro ε _ hεle
      have hprod := mul_le_mul_of_nonneg_right hεle (le_of_lt hden)
      have hcancel : (x i / (-d i)) * (-d i) = x i :=
        div_mul_cancel₀ (x i) (ne_of_gt hden)
      nlinarith
  have hfinite (s : Finset ι) :
      ∃ δ : ℝ, 0 < δ ∧
        ∀ i ∈ s, ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
          0 ≤ x i + ε * d i := by
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨1, by norm_num, ?_⟩
        intro i hi
        simp at hi
    | @insert i s hi ih =>
        obtain ⟨δi, hδi, hi_bound⟩ := hlocal i
        obtain ⟨δs, hδs, hs_bound⟩ := ih
        refine ⟨min δi δs, lt_min hδi hδs, ?_⟩
        intro j hj ε hε hεbound
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact hi_bound ε hε (le_trans hεbound (min_le_left _ _))
        · exact hs_bound j hjs ε hε (le_trans hεbound (min_le_right _ _))
  obtain ⟨δ, hδ, hbound⟩ := hfinite Finset.univ
  exact ⟨δ, hδ, fun i => hbound i (Finset.mem_univ i) δ (le_of_lt hδ) le_rfl⟩

end FairDivision.Optimization
