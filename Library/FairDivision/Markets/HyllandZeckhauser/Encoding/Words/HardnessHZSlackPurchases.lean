import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZDemandSlack
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessUniversalMass

/-!
# Positive reduced slack limits purchases

This is the common estimate preceding Claim 1 of the source paper's
quantitative local-decoding lemma. The demand-dual witness and the positive
slack on a selected group are explicit premises. In particular, this module
does not assert the market-specific reference or target price bounds.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A positive lower bound on reduced slack limits the selected quantity.
The multiplicative form avoids a division and is valid even when the set of
goods is empty. -/
theorem hzSelectedMass_mul_slack_le_twoError {A : ℕ} (ε σ : ℝ)
    (hε : 0 ≤ ε) (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (i : Fin A) (β μ : ℝ)
    (hdual : IsHZDemandDualOptimal (u i) p β μ)
    (S : Finset (Fin A))
    (hslack : ∀ g ∈ S, σ ≤ β * p g + μ - u i g) :
    σ * bundleMass x S i ≤ 2 * ε := by
  classical
  have hx := hHZ.1
  have hfeasible := hdual.2.2.2.1
  have hselected :
      (∑ g ∈ S, x i g * (β * p g + μ - u i g)) ≤
        hzRowReducedSlack u x p i β μ := by
    unfold hzRowReducedSlack
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.subset_univ S
    · intro g _ _
      exact mul_nonneg (hx.1 i g) (sub_nonneg.mpr (hfeasible g))
  calc
    σ * bundleMass x S i = ∑ g ∈ S, x i g * σ := by
      simp [bundleMass, Finset.mul_sum, mul_comm]
    _ ≤ ∑ g ∈ S, x i g * (β * p g + μ - u i g) := by
      apply Finset.sum_le_sum
      intro g hg
      exact mul_le_mul_of_nonneg_left (hslack g hg) (hx.1 i g)
    _ ≤ hzRowReducedSlack u x p i β μ := hselected
    _ ≤ 2 * ε := hzRowReducedSlack_le_twoError ε hε u x p hHZ i β μ hdual

/-- A common upper price for a finite good group bounds the buyer's
expenditure there by the price times its allocated mass. -/
theorem hzSelectedExpenditure_le_price_mul_mass {A : ℕ}
    (x : Fin A → Fin A → ℝ) (hx : IsMatchingFractional x)
    (p : Fin A → ℝ) (i : Fin A) (S : Finset (Fin A)) (P : ℝ)
    (hprice : ∀ g ∈ S, p g ≤ P) :
    (∑ g ∈ S, x i g * p g) ≤ P * bundleMass x S i := by
  classical
  calc
    (∑ g ∈ S, x i g * p g) ≤ ∑ g ∈ S, x i g * P := by
      apply Finset.sum_le_sum
      intro g hg
      exact mul_le_mul_of_nonneg_left (hprice g hg) (hx.1 i g)
    _ = P * bundleMass x S i := by
      simp [bundleMass, Finset.mul_sum, mul_comm]

/-- The expenditure form of the positive-slack purchase estimate. -/
theorem hzSelectedExpenditure_mul_slack_le_twoError_mul_price {A : ℕ}
    (ε σ P : ℝ) (hε : 0 ≤ ε) (hσ : 0 ≤ σ) (hP : 0 ≤ P)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (i : Fin A) (β μ : ℝ)
    (hdual : IsHZDemandDualOptimal (u i) p β μ)
    (S : Finset (Fin A))
    (hslack : ∀ g ∈ S, σ ≤ β * p g + μ - u i g)
    (hprice : ∀ g ∈ S, p g ≤ P) :
    σ * (∑ g ∈ S, x i g * p g) ≤ (2 * ε) * P := by
  have hmass := hzSelectedMass_mul_slack_le_twoError ε σ hε u x p
    hHZ i β μ hdual S hslack
  have hexp := hzSelectedExpenditure_le_price_mul_mass x hHZ.1 p i S P hprice
  calc
    σ * (∑ g ∈ S, x i g * p g) ≤ σ * (P * bundleMass x S i) :=
      mul_le_mul_of_nonneg_left hexp hσ
    _ = P * (σ * bundleMass x S i) := by ring
    _ ≤ P * (2 * ε) := mul_le_mul_of_nonneg_left hmass hP
    _ = (2 * ε) * P := by ring

/-- Summing the common individual bound over a finite population gives the
source paper's `2Mε` selected-mass estimate. Buyers may have different
utility rows, provided one pair of dual multipliers is optimal for all of
them and the selected group has the stated slack for every row. -/
theorem hzPopulationMass_mul_slack_le_twoError {A : ℕ} (ε σ : ℝ)
    (hε : 0 ≤ ε) (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I S : Finset (Fin A)) (β μ : ℝ)
    (hdual : ∀ i ∈ I, IsHZDemandDualOptimal (u i) p β μ)
    (hslack : ∀ i ∈ I, ∀ g ∈ S,
      σ ≤ β * p g + μ - u i g) :
    σ * (∑ i ∈ I, bundleMass x S i) ≤
      (2 * ε) * (I.card : ℝ) := by
  classical
  calc
    σ * (∑ i ∈ I, bundleMass x S i) =
        ∑ i ∈ I, σ * bundleMass x S i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ I, (2 * ε) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hzSelectedMass_mul_slack_le_twoError ε σ hε u x p hHZ
        i β μ (hdual i hi) S (hslack i hi)
    _ = (2 * ε) * (I.card : ℝ) := by simp [mul_comm]

/-- The corresponding population expenditure estimate, again without
introducing a reciprocal of the slack. -/
theorem hzPopulationExpenditure_mul_slack_le_twoError_mul_price {A : ℕ}
    (ε σ P : ℝ) (hε : 0 ≤ ε) (hσ : 0 ≤ σ) (hP : 0 ≤ P)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I S : Finset (Fin A)) (β μ : ℝ)
    (hdual : ∀ i ∈ I, IsHZDemandDualOptimal (u i) p β μ)
    (hslack : ∀ i ∈ I, ∀ g ∈ S,
      σ ≤ β * p g + μ - u i g)
    (hprice : ∀ g ∈ S, p g ≤ P) :
    σ * (∑ i ∈ I, ∑ g ∈ S, x i g * p g) ≤
      ((2 * ε) * P) * (I.card : ℝ) := by
  classical
  calc
    σ * (∑ i ∈ I, ∑ g ∈ S, x i g * p g) =
        ∑ i ∈ I, σ * (∑ g ∈ S, x i g * p g) := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ I, ((2 * ε) * P) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hzSelectedExpenditure_mul_slack_le_twoError_mul_price
        ε σ P hε hσ hP u x p hHZ i β μ (hdual i hi)
        S (hslack i hi) hprice
    _ = ((2 * ε) * P) * (I.card : ℝ) := by simp [mul_comm]

end FairDivision.FE.Hardness
