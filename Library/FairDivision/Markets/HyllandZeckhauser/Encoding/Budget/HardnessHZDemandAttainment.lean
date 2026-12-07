import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZDemandDualBridge
import FairDivision.Markets.FiniteAllocations.DivisibleBudgetDemand

/-!
# Attained individual HZ demand and its finite dual

This specializes the compiled compact budget-row/argmax machinery to the
unit-mass, unit-budget HZ buyer. The relaxed maximizing row has mass at most
one; a zero-price, zero-value good fills unused mass without altering its
utility or spending. The resulting unit-mass maximizer feeds the finite LP
bridge in `HardnessHZDemandDualBridge`.

The source Lemma 4.19 global utility gap is not asserted here. It is the
separate hypothesis needed for a strictly positive budget multiplier.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Compact demand attainment with the paper's free-filler normalization.
The vector `u` need not be nonnegative for this geometric statement. -/
theorem exists_hzUnitMassDemandMaximizer {A : ℕ}
    (u p : Fin A → ℝ) (g₀ : Fin A)
    (hp₀ : p g₀ = 0) (hu₀ : u g₀ = 0) :
    ∃ y : Fin A → ℝ,
      IsHZBudgetBundle p y ∧
      ∀ w : Fin A → ℝ,
        IsHZBudgetBundle p w →
          (∑ g : Fin A, w g * u g) ≤
            ∑ g : Fin A, y g * u g := by
  classical
  obtain ⟨z, hz⟩ :=
    FairDivision.FE.divisibleBudgetDemand_nonempty A 1 1
      (by norm_num) (by norm_num) u p
  change z ∈ Econlib.Optimization.argmax
    (FairDivision.FE.divisibleBundleUtility u)
    (FairDivision.FE.divisibleBudgetRow A 1 1 p) at hz
  have hzrow : z ∈ FairDivision.FE.divisibleBudgetRow A 1 1 p := hz.1
  have hzbest : IsMaxOn (FairDivision.FE.divisibleBundleUtility u)
      (FairDivision.FE.divisibleBudgetRow A 1 1 p) z := hz.2
  have hznonneg : ∀ g, 0 ≤ z g := hzrow.1.1
  have hzmass : (∑ g : Fin A, z g) ≤ 1 := hzrow.1.2
  have hzspend : (∑ g : Fin A, p g * z g) ≤ 1 := hzrow.2
  let δ : ℝ := 1 - ∑ g : Fin A, z g
  let y : Fin A → ℝ := fun g => z g + if g = g₀ then δ else 0
  have hδ : 0 ≤ δ := sub_nonneg.mpr hzmass
  have hynonneg : ∀ g, 0 ≤ y g := by
    intro g
    by_cases h : g = g₀
    · simpa [y, h] using add_nonneg (hznonneg g) hδ
    · simpa [y, h] using hznonneg g
  have hymass : (∑ g : Fin A, y g) = 1 := by
    have hsingle : (∑ g : Fin A, if g = g₀ then δ else 0) = δ := by simp
    simp only [y, Finset.sum_add_distrib]
    rw [hsingle]
    dsimp [δ]
    ring
  have hyspend : (∑ g : Fin A, p g * y g) ≤ 1 := by
    have heq : (∑ g : Fin A, p g * y g) =
        ∑ g : Fin A, p g * z g := by
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : g = g₀
      · subst g
        simp [y, hp₀]
      · simp [y, h]
    rw [heq]
    exact hzspend
  have hyvalue : (∑ g : Fin A, y g * u g) =
      ∑ g : Fin A, z g * u g := by
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : g = g₀
    · subst g
      simp [y, hu₀]
    · simp [y, h]
  have hutility (w : Fin A → ℝ) :
      FairDivision.FE.divisibleBundleUtility u w =
        ∑ g : Fin A, w g * u g := by
    simp [FairDivision.FE.divisibleBundleUtility,
      Fintype.linearCombination_apply, smul_eq_mul, mul_comm]
  refine ⟨y, ⟨hynonneg, hymass, hyspend⟩, ?_⟩
  intro w hw
  have hwrow : w ∈ FairDivision.FE.divisibleBudgetRow A 1 1 p := by
    exact ⟨⟨hw.1, by rw [hw.2.1]⟩, hw.2.2⟩
  have h := hzbest hwrow
  change FairDivision.FE.divisibleBundleUtility u w ≤
    FairDivision.FE.divisibleBundleUtility u z at h
  rw [hutility w, hutility z] at h
  rw [hyvalue]
  exact h

/-- The exact demand-dual witness used throughout source Claims 1 and 2.
No demand-optimum or dual-existence premise remains. A free filler and the
utility upper bound are the exact source-market assumptions. -/
theorem exists_hzDemandDual {A : ℕ}
    (u p : Fin A → ℝ) (g₀ : Fin A)
    (hu : ∀ g, u g ≤ 1)
    (hp₀ : p g₀ = 0) (hu₀ : u g₀ = 0) :
    ∃ β μ : ℝ, IsHZDemandDualOptimal u p β μ := by
  obtain ⟨y, hy, hymax⟩ :=
    exists_hzUnitMassDemandMaximizer u p g₀ hp₀ hu₀
  exact exists_hzDemandDual_of_unitMassOptimal
    u p y g₀ hu hp₀ hu₀ hy hymax

end FairDivision.FE.Hardness
