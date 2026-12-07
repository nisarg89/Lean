import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZDemandSlack
import ArithmeticPrograms.LinearProgramming.FiniteLP

/-!
# Finite demand dual for the restricted HZ source

The source paper uses a two-constraint relaxation of unit-mass demand:
`sum y ≤ 1` and `p · y ≤ 1`. Its dual has nonnegative budget and mass
multipliers. This module converts a *given* unit-mass optimum that also
bounds the relaxed problem into the exact witness expected by
`IsHZDemandDualOptimal`. Compact attainment and free filling of unused mass
at a zero-price, zero-value good are separate obligations. No assertion of
unconditional demand-dual existence is made here.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

private def hzDemandRelaxedRow {A : ℕ} (p : Fin A → ℝ) :
    Bool → Fin A → ℝ
  | true, _ => -1
  | false, g => -p g

private def hzDemandRelaxedRhs (_ : Bool) : ℝ := -1

private theorem hzDemandRelaxedRow_mass {A : ℕ}
    (p z : Fin A → ℝ) :
    (∑ g : Fin A, hzDemandRelaxedRow p true g * z g) =
      -(∑ g : Fin A, z g) := by
  calc
    (∑ g : Fin A, hzDemandRelaxedRow p true g * z g) =
        ∑ g : Fin A, -(z g) := by
          apply Finset.sum_congr rfl
          intro g _
          change (-1 : ℝ) * z g = -(z g)
          ring
    _ = -(∑ g : Fin A, z g) := by rw [Finset.sum_neg_distrib]

private theorem hzDemandRelaxedRow_spend {A : ℕ}
    (p z : Fin A → ℝ) :
    (∑ g : Fin A, hzDemandRelaxedRow p false g * z g) =
      -(∑ g : Fin A, p g * z g) := by
  calc
    (∑ g : Fin A, hzDemandRelaxedRow p false g * z g) =
        ∑ g : Fin A, -(p g * z g) := by
          apply Finset.sum_congr rfl
          intro g _
          change -(p g) * z g = -(p g * z g)
          ring
    _ = -(∑ g : Fin A, p g * z g) := by rw [Finset.sum_neg_distrib]

/-- If a unit-mass demand optimum also dominates every relaxed feasible
bundle, finite strong duality produces the exact optimal multipliers used by
the HZ allocated-slack argument. The relaxed dominance premise will follow
from compact attainment plus filling unused mass with a free zero-value good. -/
theorem exists_hzDemandDual_of_relaxedOptimal {A : ℕ}
    (u p y : Fin A → ℝ)
    (hu : ∀ g, u g ≤ 1)
    (hy : IsHZBudgetBundle p y)
    (hymax : ∀ z : Fin A → ℝ,
      (∀ g, 0 ≤ z g) →
      (∑ g : Fin A, z g) ≤ 1 →
      (∑ g : Fin A, p g * z g) ≤ 1 →
      (∑ g : Fin A, z g * u g) ≤
        ∑ g : Fin A, y g * u g) :
    ∃ β μ : ℝ, IsHZDemandDualOptimal u p β μ := by
  classical
  let V : ℝ := ∑ g : Fin A, y g * u g
  have hfeas : ∃ z : Fin A → ℝ,
      (∀ b : Bool,
        hzDemandRelaxedRhs b ≤
          ∑ g : Fin A, hzDemandRelaxedRow p b g * z g) ∧
      (∀ g, 0 ≤ z g) := by
    refine ⟨y, ?_, hy.1⟩
    intro b
    cases b
    · rw [hzDemandRelaxedRow_spend]
      change (-1 : ℝ) ≤ -(∑ g : Fin A, p g * y g)
      linarith [hy.2.2]
    · rw [hzDemandRelaxedRow_mass]
      change (-1 : ℝ) ≤ -(∑ g : Fin A, y g)
      rw [hy.2.1]
  have hbound : ∀ z : Fin A → ℝ,
      (∀ b : Bool,
        hzDemandRelaxedRhs b ≤
          ∑ g : Fin A, hzDemandRelaxedRow p b g * z g) →
      (∀ g, 0 ≤ z g) →
      -V ≤ ∑ g : Fin A, (-u g) * z g := by
    intro z hz hnonneg
    have hmass : (∑ g : Fin A, z g) ≤ 1 := by
      have h := hz true
      rw [hzDemandRelaxedRow_mass] at h
      change (-1 : ℝ) ≤ -(∑ g : Fin A, z g) at h
      linarith
    have hspend : (∑ g : Fin A, p g * z g) ≤ 1 := by
      have h := hz false
      rw [hzDemandRelaxedRow_spend] at h
      change (-1 : ℝ) ≤ -(∑ g : Fin A, p g * z g) at h
      linarith
    have hmax := hymax z hnonneg hmass hspend
    have hcost : (∑ g : Fin A, (-u g) * z g) =
        -(∑ g : Fin A, z g * u g) := by
      calc
        (∑ g : Fin A, (-u g) * z g) =
            ∑ g : Fin A, -(z g * u g) := by
              apply Finset.sum_congr rfl
              intro g _
              ring
        _ = -(∑ g : Fin A, z g * u g) := by
          rw [Finset.sum_neg_distrib]
    rw [hcost]
    dsimp [V] at hmax ⊢
    linarith
  obtain ⟨lam, hlam, hcol, hvalue⟩ :=
    FairDivision.Optimization.lp_strong_duality_finite
      (hzDemandRelaxedRow p) hzDemandRelaxedRhs
      (fun g : Fin A => -u g) (-V) hfeas hbound
  let β : ℝ := lam false
  let μ : ℝ := lam true
  have hβ0 : 0 ≤ β := hlam false
  have hμ0 : 0 ≤ μ := hlam true
  have hdual : ∀ g, u g ≤ β * p g + μ := by
    intro g
    have h := hcol g
    rw [Fintype.sum_bool] at h
    change lam true * (-1) + lam false * (-p g) ≤ -u g at h
    dsimp [β, μ]
    nlinarith
  have hdualValue : β + μ ≤ V := by
    rw [Fintype.sum_bool] at hvalue
    change -V ≤ lam true * (-1) + lam false * (-1) at hvalue
    dsimp [β, μ]
    linarith
  have hweak : V ≤ β + μ := by
    have hterm : (∑ g : Fin A, y g * u g) ≤
        ∑ g : Fin A, y g * (β * p g + μ) := by
      apply Finset.sum_le_sum
      intro g _
      exact mul_le_mul_of_nonneg_left (hdual g) (hy.1 g)
    have hsum : (∑ g : Fin A, y g * (β * p g + μ)) =
        β * (∑ g : Fin A, p g * y g) +
          μ * (∑ g : Fin A, y g) := by
      calc
        (∑ g : Fin A, y g * (β * p g + μ)) =
            ∑ g : Fin A, (β * (p g * y g) + μ * y g) := by
              apply Finset.sum_congr rfl
              intro g _
              ring
        _ = β * (∑ g : Fin A, p g * y g) +
            μ * (∑ g : Fin A, y g) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum, hy.2.1] at hterm
    have hbudget := mul_le_mul_of_nonneg_left hy.2.2 hβ0
    dsimp [V]
    linarith
  have hvalueEq : V = β + μ := le_antisymm hweak hdualValue
  have hVone : V ≤ 1 := by
    have hterms : (∑ g : Fin A, y g * u g) ≤
        ∑ g : Fin A, y g := by
      apply Finset.sum_le_sum
      intro g _
      nlinarith [mul_le_mul_of_nonneg_left (hu g) (hy.1 g)]
    rw [hy.2.1] at hterms
    exact hterms
  have hβ1 : β ≤ 1 := by linarith
  refine ⟨β, μ, hβ0, hβ1, hμ0, hdual, y, hy, ?_⟩
  exact hvalueEq

/-- A zero-price, zero-value good fills the slack in a relaxed demand
bundle without changing either expenditure or utility. Thus a unit-mass
maximizer also bounds the relaxed demand LP. -/
theorem hzRelaxedOptimal_of_unitMassOptimal {A : ℕ}
    (u p y : Fin A → ℝ) (g₀ : Fin A)
    (hp₀ : p g₀ = 0) (hu₀ : u g₀ = 0)
    (hymax : ∀ z : Fin A → ℝ,
      IsHZBudgetBundle p z →
        (∑ g : Fin A, z g * u g) ≤
          ∑ g : Fin A, y g * u g)
    (z : Fin A → ℝ)
    (hznonneg : ∀ g, 0 ≤ z g)
    (hzmass : (∑ g : Fin A, z g) ≤ 1)
    (hzspend : (∑ g : Fin A, p g * z g) ≤ 1) :
    (∑ g : Fin A, z g * u g) ≤
      ∑ g : Fin A, y g * u g := by
  classical
  let δ : ℝ := 1 - ∑ g : Fin A, z g
  let z' : Fin A → ℝ := fun g => z g + if g = g₀ then δ else 0
  have hδ : 0 ≤ δ := sub_nonneg.mpr hzmass
  have hz'nonneg : ∀ g, 0 ≤ z' g := by
    intro g
    by_cases h : g = g₀
    · simpa [z', h] using add_nonneg (hznonneg g) hδ
    · simpa [z', h] using hznonneg g
  have hz'mass : (∑ g : Fin A, z' g) = 1 := by
    have hsingle : (∑ g : Fin A, if g = g₀ then δ else 0) = δ := by simp
    simp only [z', Finset.sum_add_distrib]
    rw [hsingle]
    dsimp [δ]
    ring
  have hz'spend : (∑ g : Fin A, p g * z' g) ≤ 1 := by
    have heq : (∑ g : Fin A, p g * z' g) =
        ∑ g : Fin A, p g * z g := by
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : g = g₀
      · subst g
        simp [z', hp₀]
      · simp [z', h]
    rw [heq]
    exact hzspend
  have hz'value : (∑ g : Fin A, z' g * u g) =
      ∑ g : Fin A, z g * u g := by
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : g = g₀
    · subst g
      simp [z', hu₀]
    · simp [z', h]
  have hbest := hymax z' ⟨hz'nonneg, hz'mass, hz'spend⟩
  rw [hz'value] at hbest
  exact hbest

/-- A unit-mass optimizer and a free filler give the exact finite demand
dual. The only remaining existence obligation is the maximizer of the
compact budget simplex. -/
theorem exists_hzDemandDual_of_unitMassOptimal {A : ℕ}
    (u p y : Fin A → ℝ) (g₀ : Fin A)
    (hu : ∀ g, u g ≤ 1)
    (hp₀ : p g₀ = 0) (hu₀ : u g₀ = 0)
    (hy : IsHZBudgetBundle p y)
    (hymax : ∀ z : Fin A → ℝ,
      IsHZBudgetBundle p z →
        (∑ g : Fin A, z g * u g) ≤
          ∑ g : Fin A, y g * u g) :
    ∃ β μ : ℝ, IsHZDemandDualOptimal u p β μ := by
  exact exists_hzDemandDual_of_relaxedOptimal u p y hu hy
    (hzRelaxedOptimal_of_unitMassOptimal u p y g₀ hp₀ hu₀ hymax)

/-- Lemma 4.19's utility gap and a utility-one option force the budget
multiplier to be positive. This is the quantitative form used in Claim 1;
no bound on the option's price is assumed. -/
theorem hzDemandDual_budgetMultiplier_gap {A : ℕ}
    (u p : Fin A → ℝ) (β μ gap : ℝ) (g : Fin A)
    (hdual : IsHZDemandDualOptimal u p β μ)
    (hgap : β + μ ≤ 1 - gap)
    (hgap0 : 0 < gap)
    (hgood : u g = 1) :
    gap ≤ β * (p g - 1) := by
  have hcol := hdual.2.2.2.1 g
  rw [hgood] at hcol
  nlinarith

/-- In particular the budget multiplier is strictly positive; the
utility-one option's price must exceed one. -/
theorem hzDemandDual_budgetMultiplier_pos {A : ℕ}
    (u p : Fin A → ℝ) (β μ gap : ℝ) (g : Fin A)
    (hdual : IsHZDemandDualOptimal u p β μ)
    (hgap : β + μ ≤ 1 - gap)
    (hgap0 : 0 < gap)
    (hgood : u g = 1) :
    0 < β ∧ 1 < p g := by
  have hβ0 := hdual.1
  have hg := hzDemandDual_budgetMultiplier_gap
    u p β μ gap g hdual hgap hgap0 hgood
  constructor
  · by_contra h
    have hβ : β = 0 := le_antisymm (le_of_not_gt h) hβ0
    rw [hβ] at hg
    norm_num at hg
    linarith
  · by_contra h
    have hp : p g - 1 ≤ 0 := by linarith
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hβ0 hp
    linarith

end FairDivision.FE.Hardness
