import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPValue
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPSolver
import Lax109476Proofs.RationalFeasibility
import Mathlib.Tactic

/-!
# Rational normalized supporting dual from the actual common-gain LP reply

The LP solver's optimal certificate has exact rational coordinates.  Its
dual rows are the paper's welfare weights, potentials, and prices.  We
replace each price by the least supporting rational price, so identical
columns receive the same price and globally zero columns receive zero.
The objective comparison to the real common-gain supremum is explicit.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax109476.LinearProgram Lax109476.RationalCertificates
open Lax109476.RationalEncoding
open FairDivision.Optimization.LaxCertificateDecoder

/-- Exact rational primal value agrees with its real interpretation. -/
theorem primalValue_cast {m n : ℕ}
    (P : Program ℚ m n) (z : Fin n → ℚ) :
    ((primalValue P z : ℚ) : ℝ) =
      primalValue (toReal P) (realVector z) := by
  simp [primalValue, toReal, realVector, Rat.cast_sum, Rat.cast_mul]

/-- A rational matching spends less after every item price is reduced. -/
theorem spendingRat_mono {A : ℕ}
    (p q : Fin A → ℚ) (x : Fin A → Fin A → ℚ)
    (hx : ∀ i g, 0 ≤ x i g)
    (hpq : ∀ g, p g ≤ q g) (i : Fin A) :
    spendingRat p x i ≤ spendingRat q x i := by
  unfold spendingRat
  apply Finset.sum_le_sum
  intro g _
  exact mul_le_mul_of_nonneg_left (hpq g) (hx i g)

/-- A parsed optimum provides the rational normalized common dual and
an objective bound by the manuscript's real common-improvement number. -/
theorem exists_rational_commonDual_normalized {A : ℕ}
    (hA : 0 < A)
    (w x : Fin A → Fin A → ℚ)
    (hw : ∀ i g,
      0 ≤ (w i g : ℝ) ∧ (w i g : ℝ) ≤ 1)
    (hx : IsMatchingFractional
      (fun i g => (x i g : ℝ))) :
    ∃ primal : Fin (Fintype.card (CommonLPVar A)) → ℚ,
    ∃ dual : Fin (Fintype.card (CommonLPRow A)) → ℚ,
    ∃ α ξ p s : Fin A → ℚ,
      readCertificate
        (Fintype.card (CommonLPRow A))
        (Fintype.card (CommonLPVar A))
        (Lax109476Proofs.RamUniformSolver.solve
          (encodeProgram (program w x))) =
          some (.optimal primal dual) ∧
      α = weight dual ∧ ξ = potential dual ∧
      p = minimalPriceRat hA w α ξ ∧
      (∀ i, s i = slackRat w x α ξ p i) ∧
      (∀ i, 0 ≤ α i) ∧
      (∑ i : Fin A, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧
      (∀ g, 0 ≤ p g) ∧
      (∀ i g, α i * w i g ≤ ξ i + p g) ∧
      ((∑ i : Fin A, s i : ℚ) : ℝ) ≤
        commonGainSup
          (fun i g => (w i g : ℝ))
          (fun i g => (x i g : ℝ)) ∧
      (∀ g h, (∀ i, w i g = w i h) → p g = p h) ∧
      (∀ g, (∀ i, w i g = 0) → p g = 0) := by
  obtain ⟨primal, dual, hread, hvalid⟩ :=
    read_commonLP_optimal hA w x hw hx
  obtain ⟨hprimal, hdual, hobjectives⟩ := hvalid
  obtain ⟨hα, hαsum, hξ, hpraw, hrawSupport⟩ :=
    dual_feasible_support w x dual hdual
  let α : Fin A → ℚ := weight dual
  let ξ : Fin A → ℚ := potential dual
  let p : Fin A → ℚ := minimalPriceRat hA w α ξ
  let s : Fin A → ℚ := slackRat w x α ξ p
  have hp : ∀ g, 0 ≤ p g :=
    fun g => minimalPriceRat_nonneg hA w α ξ g
  have hsupport : ∀ i g, α i * w i g ≤ ξ i + p g :=
    fun i g => minimalPriceRat_supports hA w α ξ i g
  have hpriceLe : ∀ g, p g ≤ price dual g :=
    fun g => minimalPriceRat_le hA w α ξ (price dual)
      hrawSupport hpraw g
  have hslackLe : ∀ i,
      s i ≤ slackRat w x (weight dual) (potential dual)
        (price dual) i := by
    intro i
    have hsp := spendingRat_mono p (price dual) x
      (fun j g => by
        have hjg : (0 : ℝ) ≤ (x j g : ℝ) := hx.1 j g
        exact (Rat.cast_nonneg (K := ℝ)).mp hjg) hpriceLe i
    dsimp [s, slackRat, α, ξ]
    linarith
  have hsumLe : (∑ i : Fin A, s i) ≤
      dualValue (program w x) dual := by
    calc
      (∑ i : Fin A, s i) ≤
          ∑ i : Fin A,
            slackRat w x (weight dual) (potential dual)
              (price dual) i := by
                apply Finset.sum_le_sum
                intro i _
                exact hslackLe i
      _ = dualValue (program w x) dual := by
        apply sum_slackRat_eq_dualValue
        intro g
        have hcolReal : (∑ i : Fin A, (x i g : ℝ)) = 1 := hx.2.2 g
        apply Rat.cast_injective (α := ℝ)
        simpa only [Rat.cast_sum, Rat.cast_one] using hcolReal
  have hrealPrimal : PrimalFeasible
      (toReal (program w x)) (realVector primal) :=
    Lax109476Proofs.RationalFeasibility.cast_feasible
      (program w x) primal hprimal
  have hsupBound := program_real_value_le_sup hA w x
    hw hx (realVector primal) hrealPrimal
  have htotal : ((∑ i : Fin A, s i : ℚ) : ℝ) ≤
      commonGainSup
        (fun i g => (w i g : ℝ))
        (fun i g => (x i g : ℝ)) := by
    have hrat : (∑ i : Fin A, s i) ≤
        primalValue (program w x) primal := by
      rw [hobjectives]
      exact hsumLe
    have hcast : ((∑ i : Fin A, s i : ℚ) : ℝ) ≤
        ((primalValue (program w x) primal : ℚ) : ℝ) := by
      exact (Rat.cast_le (K := ℝ)).mpr hrat
    rw [primalValue_cast] at hcast
    exact hcast.trans hsupBound
  refine ⟨primal, dual, α, ξ, p, s,
    hread, rfl, rfl, rfl, (fun _ => rfl),
    hα, hαsum, hξ, hp, hsupport, htotal, ?_, ?_⟩
  · intro g h hcols
    exact minimalPriceRat_identical hA w α ξ g h hcols
  · intro g hzero
    exact minimalPriceRat_zeroColumn hA w α ξ hξ g hzero

end RationalCommonLP
end FairDivision.FE.Hardness
