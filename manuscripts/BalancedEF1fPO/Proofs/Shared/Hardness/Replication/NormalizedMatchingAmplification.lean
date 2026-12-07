import FairDivision.Markets.Matching.HardnessMatchingBasics

/-!
# The current matching source's additive-to-multiplicative estimate

This is the normalization paragraph following `eq:tv-additive-envy` in the
current manuscript (commit 01aad738bb43311e6f71ec684395b92969a950d5).
It is the immediate `FairnessChildren.amplification` child of the saved exact
hardness parent, stated using existing matching definitions without importing
the pending PPAD backend. Upper value bounds are unnecessary here; nonnegative
values and either a zero row or a unit-valued good suffice.
-/

set_option autoImplicit false

namespace FEBlueprint.NormalizedMatchingAmplification

open FairDivision.FE.Hardness

/-- Completeness of each source good identifies total cross-bundle utility. -/
private theorem sum_crossValue {n : ℕ} (w x : Fin n → Fin n → ℝ)
    (hx : IsMatchingFractional x) (i : Fin n) :
    (∑ j : Fin n, crossValue w x i j) = ∑ g : Fin n, w i g := by
  unfold crossValue
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hx.2.2, one_mul]

/-- Exact paper amplification: summing additive envy yields enough own
utility in each nonzero normalized row to absorb `2/Q` multiplicatively.
The source allocation and its column sums are kept unchanged. -/
theorem multiplicativeEF_of_additive {n Q : ℕ}
    (_hn : 0 < n) (hQ : 0 < Q) (δ : ℝ)
    (_hδ : 0 < δ) (hδone : δ ≤ 1)
    (hlarge : 4 * (n : ℝ) ≤ δ * (Q : ℝ))
    (w x : Fin n → Fin n → ℝ)
    (hw : ∀ i g, 0 ≤ w i g)
    (hnormal : ∀ i, (∀ g, w i g = 0) ∨ ∃ g, w i g = 1)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF (2 / (Q : ℝ)) w x) :
    ∀ i j, crossValue w x i j ≤ (1 + δ) * crossValue w x i i := by
  intro i j
  rcases hnormal i with hzero | ⟨g, hg⟩
  · simp [crossValue, hzero]
  · have hQreal : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have htotal : 1 ≤ ∑ g : Fin n, w i g := by
      rw [← hg]
      exact Finset.single_le_sum (fun a _ => hw i a) (Finset.mem_univ g)
    have hSum : (∑ g : Fin n, w i g) -
        (n : ℝ) * crossValue w x i i ≤ (n : ℝ) * (2 / (Q : ℝ)) := by
      have h := Finset.sum_le_sum (fun k (_hk : k ∈ (Finset.univ : Finset (Fin n))) =>
        hEF i k)
      simpa only [Finset.sum_sub_distrib, sum_crossValue w x hx i,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
    have hQlarge : 4 * (n : ℝ) ≤ (Q : ℝ) :=
      hlarge.trans (by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hδone (le_of_lt hQreal))
    have hsmall : (n : ℝ) * (2 / (Q : ℝ)) ≤ 1 / 2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hQreal).mpr
      linarith only [hQlarge]
    have hown : 0 ≤ crossValue w x i i := by
      exact Finset.sum_nonneg (fun a _ => mul_nonneg (hx.1 i a) (hw i a))
    have hownLower : 1 / 2 ≤ (n : ℝ) * crossValue w x i i := by
      linarith only [htotal, hSum, hsmall]
    have hscale := mul_le_mul_of_nonneg_right hlarge hown
    have herror : 2 / (Q : ℝ) ≤ δ * crossValue w x i i := by
      apply (div_le_iff₀ hQreal).mpr
      nlinarith only [hownLower, hscale]
    have henvy := hEF i j
    nlinarith only [henvy, herror]

end FEBlueprint.NormalizedMatchingAmplification

#print axioms FEBlueprint.NormalizedMatchingAmplification.multiplicativeEF_of_additive
