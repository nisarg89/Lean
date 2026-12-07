import FairDivision.Markets.HyllandZeckhauser.Support.HardnessCommonLPForm
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessMinimalPrices

/-!
# The common-improvement LP dual witness

This derives welfare weights, row potentials, and item prices from the
finite LP strong-duality theorem. The bounded common-gain objective is the
paper's `t*`. The separate minimal-price module normalizes prices across
identical and globally zero columns.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A matching spends the total of all item prices. -/
theorem sum_matchingSpending_eq_sum_prices {A : ℕ}
    (p : Fin A → ℝ) (x : Fin A → Fin A → ℝ)
    (hx : IsMatchingFractional x) :
    (∑ i : Fin A, matchingSpending p x i) = ∑ g : Fin A, p g := by
  simp only [matchingSpending]
  rw [Finset.sum_comm]
  calc
    (∑ g : Fin A, ∑ i : Fin A, x i g * p g) =
        ∑ g : Fin A, (∑ i : Fin A, x i g) * p g := by
          simp only [Finset.sum_mul]
    _ = ∑ g : Fin A, p g := by simp [hx.2.2]

/-- The sum of supporting-price slacks is the assignment-dual objective
minus the incumbent weighted welfare. -/
theorem sum_matchingSupportSlack {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (α ξ p s : Fin A → ℝ)
    (hx : IsMatchingFractional x)
    (hsupport : IsMatchingPriceSupport w x α ξ p s) :
    (∑ i : Fin A, s i) =
      (∑ i : Fin A, ξ i) + (∑ g : Fin A, p g) -
        ∑ i : Fin A, α i * crossValue w x i i := by
  simp_rw [hsupport.2]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_matchingSpending_eq_sum_prices p x hx]

/-- Weak duality: any normalized feasible price support has total slack
at least the maximum common improvement. -/
theorem commonGainSup_le_supportSlack_general {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (hx : IsMatchingFractional x)
    (α ξ p s : Fin A → ℝ)
    (hα : ∀ i, 0 ≤ α i)
    (hαsum : (∑ i : Fin A, α i) = 1)
    (hsupport : IsMatchingPriceSupport w x α ξ p s) :
    commonGainSup w x ≤ ∑ i : Fin A, s i := by
  have hne : ({t : ℝ | FeasibleCommonGain w x t}).Nonempty :=
    ⟨0, feasibleCommonGain_zero w x hx⟩
  unfold commonGainSup
  apply csSup_le hne
  intro t ht
  obtain ⟨y, hy, hgain⟩ := ht
  have hbundle (i : Fin A) :
      α i * crossValue w y i i ≤ ξ i + matchingSpending p y i := by
    apply matchingPriceSupport_bundle_bound w y α ξ p
      (fun j => ξ j + matchingSpending p y j - α j * crossValue w y j j) hy
    exact ⟨hsupport.1, fun _ => rfl⟩
  have hbundlesum :
      (∑ i : Fin A, α i * crossValue w y i i) ≤
        (∑ i : Fin A, ξ i) + (∑ g : Fin A, p g) := by
    calc
      (∑ i : Fin A, α i * crossValue w y i i) ≤
          ∑ i : Fin A, (ξ i + matchingSpending p y i) := by
            apply Finset.sum_le_sum
            intro i _
            exact hbundle i
      _ = (∑ i : Fin A, ξ i) + (∑ g : Fin A, p g) := by
        rw [Finset.sum_add_distrib, sum_matchingSpending_eq_sum_prices p y hy]
  have hweighted :
      t ≤ ∑ i : Fin A,
        α i * (crossValue w y i i - crossValue w x i i) := by
    calc
      t = (∑ i : Fin A, α i) * t := by rw [hαsum]; ring
      _ = ∑ i : Fin A, α i * t := by rw [Finset.sum_mul]
      _ ≤ ∑ i : Fin A,
          α i * (crossValue w y i i - crossValue w x i i) := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_left (hgain i) (hα i)
  have hslack := sum_matchingSupportSlack w x α ξ p s hx hsupport
  have hweighted' :
      (∑ i : Fin A,
        α i * (crossValue w y i i - crossValue w x i i)) =
      (∑ i : Fin A, α i * crossValue w y i i) -
        (∑ i : Fin A, α i * crossValue w x i i) := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [hweighted'] at hweighted
  linarith

/-- Original unit-value interface to the same weak-duality proof. -/
theorem commonGainSup_le_supportSlack {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (hx : IsMatchingFractional x)
    (α ξ p s : Fin A → ℝ)
    (hα : ∀ i, 0 ≤ α i)
    (hαsum : (∑ i : Fin A, α i) = 1)
    (hsupport : IsMatchingPriceSupport w x α ξ p s) :
    commonGainSup w x ≤ ∑ i : Fin A, s i  := by
  exact commonGainSup_le_supportSlack_general hA w x hx α ξ p s hα hαsum hsupport

/-- Strong LP duality supplies a normalized supporting-price witness whose
total slack is exactly the maximum common improvement. -/
theorem exists_commonImprovementDual_of_bddAbove {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g)
    (hx : IsMatchingFractional x)
    (hBounded : BddAbove {t : ℝ | FeasibleCommonGain w x t}) :
    ∃ α ξ p s : Fin A → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i : Fin A, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧ (∀ g, 0 ≤ p g) ∧
      IsMatchingPriceSupport w x α ξ p s ∧
      (∑ i : Fin A, s i) = commonGainSup w x := by
  obtain ⟨u, hu, hcol, hvalue⟩ :=
    FairDivision.Optimization.lp_strong_duality_finite
      (commonLP_A w) (commonLP_b w x) commonLP_c
      (-commonGainSup w x)
      (commonLP_feasible_baseline w x hx)
      (commonLP_lowerBound_of_bddAbove hA w x hw hx hBounded)
  let α : Fin A → ℝ := fun i => u (.inr i)
  let ξ : Fin A → ℝ := fun i => u (.inl (.inl i))
  let p : Fin A → ℝ := fun g => u (.inl (.inr g))
  let s : Fin A → ℝ := fun i =>
    ξ i + matchingSpending p x i - α i * crossValue w x i i
  have hα : ∀ i, 0 ≤ α i := fun i => hu (.inr i)
  have hξ : ∀ i, 0 ≤ ξ i := fun i => hu (.inl (.inl i))
  have hp : ∀ g, 0 ≤ p g := fun g => hu (.inl (.inr g))
  have hαsum : (∑ i : Fin A, α i) = 1 := by
    have hplus := hcol (.inr true)
    have hminus := hcol (.inr false)
    rw [commonLP_dual_gainPlus_eq] at hplus
    rw [commonLP_dual_gainMinus_eq] at hminus
    simp only [commonLP_c] at hplus hminus
    change -(∑ i : Fin A, α i) ≤ -1 at hplus
    change (∑ i : Fin A, α i) ≤ 1 at hminus
    linarith
  have hsupport : IsMatchingPriceSupport w x α ξ p s := by
    constructor
    · intro i g
      have h := hcol (.inl (i, g))
      rw [commonLP_dual_entry_eq] at h
      simp only [commonLP_c] at h
      change -ξ i - p g + α i * w i g ≤ 0 at h
      linarith
    · intro i
      rfl
  have hweak := commonGainSup_le_supportSlack_general hA w x hx
    α ξ p s hα hαsum hsupport
  have hslack := sum_matchingSupportSlack w x α ξ p s hx hsupport
  rw [commonLP_dual_value_eq] at hvalue
  have hstrong : (∑ i : Fin A, s i) ≤ commonGainSup w x := by
    change -commonGainSup w x ≤
      -(∑ i : Fin A, ξ i) - (∑ g : Fin A, p g) +
        ∑ i : Fin A, α i * crossValue w x i i at hvalue
    linarith
  exact ⟨α, ξ, p, s, hα, hαsum, hξ, hp, hsupport,
    le_antisymm hstrong hweak⟩

/-- Historical unit-bound interface; strong duality and its proof occur once. -/
theorem exists_commonImprovementDual {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (hx : IsMatchingFractional x) :
    ∃ α ξ p s : Fin A → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i : Fin A, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧ (∀ g, 0 ≤ p g) ∧
      IsMatchingPriceSupport w x α ξ p s ∧
      (∑ i : Fin A, s i) = commonGainSup w x  := by
  exact exists_commonImprovementDual_of_bddAbove hA w x (fun i g => (hw i g).1) hx
    (feasibleCommonGain_bddAbove hA w x hw hx)

end FairDivision.FE.Hardness
