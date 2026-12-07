import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisiblePositiveDualNormalization
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PerturbationEfficiency
import FairDivision.Computation.Optimization.Duality.DualShift

/-!
# Anchored box for a divisible positive dual

Every equal-mass row has positive mass when `m,n>0`. A positive entry is a
tight dual edge. Comparing its dual equality with another agent's dual
inequality bounds the spread of row potentials by twice the largest weighted
singleton value, exactly as in the manuscript's Section 5 argument.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every row of a nonempty equal-mass fractional allocation has a positive
item coordinate. -/
theorem divisible_row_has_positive_entry {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → Fin m → ℝ) (hx : IsEqualMassFractional x)
    (i : Fin n) : ∃ g : Fin m, 0 < x i g := by
  have hmass : 0 < (m : ℝ) / (n : ℝ) :=
    div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  by_contra h
  simp only [not_exists, not_lt] at h
  have hnonpos : (∑ g : Fin m, x i g) ≤ 0 :=
    Finset.sum_nonpos (fun g _ => h g)
  linarith [hx.2.2 i]

/-- A normalized positive welfare weight bounds every weighted singleton
value by the original singleton bound. -/
theorem normalized_divisible_weighted_value_abs_le {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (β : Fin n → ℝ)
    (hβ : ∀ i, 0 < β i) (hsum : ∑ i : Fin n, β i = 1)
    (V : ℝ) (hV : ∀ i g, |v i g| ≤ V)
    (i : Fin n) (g : Fin m) : |β i * v i g| ≤ V := by
  have hβle : β i ≤ 1 :=
    normalizedWeight_le_one β (fun j => le_of_lt (hβ j)) hsum i
  rw [abs_mul, abs_of_nonneg (le_of_lt (hβ i))]
  calc
    β i * |v i g| ≤ 1 * |v i g| :=
      mul_le_mul_of_nonneg_right hβle (abs_nonneg _)
    _ ≤ V := by simpa using hV i g

/-- Tightness on the positive support bounds every pair of row potentials. -/
theorem divisible_positive_dual_potential_spread {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (v x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x)
    (β ζ : Fin n → ℝ) (q : Fin m → ℝ)
    (hβ : ∀ i, 0 < β i) (hsum : ∑ i : Fin n, β i = 1)
    (hd : Optimization.DualFeasible v β ζ q)
    (htight : ∀ i g, x i g ≠ 0 → β i * v i g = ζ i + q g)
    (V : ℝ) (hV : ∀ i g, |v i g| ≤ V)
    (i j : Fin n) : |ζ i - ζ j| ≤ 2 * V := by
  have hle (a b : Fin n) : ζ a - ζ b ≤ 2 * V := by
    obtain ⟨g, hg⟩ := divisible_row_has_positive_entry hn hm x hx a
    have hta := htight a g (ne_of_gt hg)
    have hdb := hd b g
    have ha := (abs_le.mp
      (normalized_divisible_weighted_value_abs_le v β hβ hsum V hV a g)).2
    have hb := (abs_le.mp
      (normalized_divisible_weighted_value_abs_le v β hβ hsum V hV b g)).1
    linarith
  apply abs_le.mpr
  constructor
  · have h := hle j i
    linarith
  · exact hle i j

/-- The manuscript's normalized positive weights and anchored potential box
exist at every Pareto-optimal equal-mass divisible allocation. -/
theorem exists_boxed_normalized_divisible_dual_of_pareto {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (v x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x) (hpo : IsDivisiblePO v x)
    (anchor : Fin n) (V : ℝ) (hV : ∀ i g, |v i g| ≤ V) :
    ∃ β ζ : Fin n → ℝ, ∃ q : Fin m → ℝ,
      (∀ i, 0 < β i) ∧
      (∑ i : Fin n, β i) = 1 ∧
      ζ anchor = 0 ∧
      (∀ i, |ζ i| ≤ 2 * V) ∧
      Optimization.DualFeasible v β ζ q ∧
      (∀ i g, x i g ≠ 0 → β i * v i g = ζ i + q g) ∧
      Optimization.weightedWelfare v β x = divisibleDualObjective ζ q := by
  obtain ⟨β, ξ, p, hβ, hsum, hd, htight, _⟩ :=
    exists_normalized_positive_divisible_dual_of_pareto hn v x hx hpo
  let ζ := Optimization.shiftedPotential ξ (ξ anchor)
  let q := Optimization.shiftedPrice p (ξ anchor)
  have hζanchor : ζ anchor = 0 := by simp [ζ, Optimization.shiftedPotential]
  have hζbox (i : Fin n) : |ζ i| ≤ 2 * V := by
    simpa only [ζ, Optimization.shiftedPotential] using
      divisible_positive_dual_potential_spread hn hm v x hx β ξ p
        hβ hsum hd htight V hV i anchor
  have hdshift : Optimization.DualFeasible v β ζ q :=
    Optimization.shiftedDualFeasible v β ξ p (ξ anchor) hd
  have htightshift (i : Fin n) (g : Fin m) (hig : x i g ≠ 0) :
      β i * v i g = ζ i + q g := by
    dsimp [ζ, q, Optimization.shiftedPotential, Optimization.shiftedPrice]
    linarith [htight i g hig]
  exact ⟨β, ζ, q, hβ, hsum, hζanchor, hζbox, hdshift, htightshift,
    divisible_welfare_eq_dual_of_supported v β ζ q x hx htightshift⟩

end FairDivision.FE
