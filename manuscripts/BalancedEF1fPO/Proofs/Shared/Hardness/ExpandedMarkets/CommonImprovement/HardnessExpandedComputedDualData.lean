import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedComputedCommonDual
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalValue
import Mathlib.Tactic

/-!
# Interpret the actual common-dual certificate on the expanded market

The physical common-gain query uses the rational expanded value table.
This shared cast adapter supplies the manuscript's real supporting-price
properties for that exact table and that exact parsed dual. It also
retains the rational minimal-price formula used by the physical scan.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open RationalCommonLP
open Lax109476.RationalCertificates Lax109476.RationalEncoding
open FairDivision.Optimization.LaxCertificateDecoder

def IsComputedExpandedDual {n k T d : ℕ}
    (hA : 0 < expandedAgentCount n k T)
    (u : Fin n → Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (dual : Fin (Fintype.card (CommonLPRow (expandedAgentCount n k T))) → ℚ) : Prop :=
  let w := expandedSquareValueRatExplicit (k := k) (T := T) (d := d) u
  let α := weight dual
  let ξ := potential dual
  let p := minimalPriceRat hA w α ξ
  let s := slackRat w x α ξ p
  (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧
    (∀ i, 0 ≤ ξ i) ∧ (∀ g, 0 ≤ p g) ∧
    IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) (fun i g => (u i g : ℝ)))
      (fun a g => (x a g : ℝ))
      (fun i => (α i : ℝ)) (fun i => (ξ i : ℝ))
      (fun g => (p g : ℝ)) (fun i => (s i : ℝ)) ∧
    (∀ i, 0 ≤ s i) ∧
    ((∑ i, s i : ℚ) : ℝ) = commonGainSup
      (expandedSquareValueExplicit (d := d) (fun i g => (u i g : ℝ)))
      (fun a g => (x a g : ℝ)) ∧
    (∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) (fun i j => (u i j : ℝ)) a g =
        expandedSquareValueExplicit (d := d) (fun i j => (u i j : ℝ)) a h) → p g = p h) ∧
    (∀ g,
      (∀ a, expandedSquareValueExplicit (d := d) (fun i j => (u i j : ℝ)) a g = 0) → p g = 0) ∧
    (∀ m : ℚ, (∀ i, α i ≤ m) → ∀ g, p g ≤ m)

/-- Actual rational expanded values are in the manuscript's unit interval. -/
theorem expandedRationalUnitBounds {n k T d : ℕ}
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      (u i g : ℝ) = 0 ∨ (u i g : ℝ) = 1 / 2 ∨ (u i g : ℝ) = 1) :
    ∀ a g : Fin (expandedAgentCount n k T),
      0 ≤ (expandedSquareValueRatExplicit (d := d) u a g : ℝ) ∧
        (expandedSquareValueRatExplicit (d := d) u a g : ℝ) ≤ 1 := by
  intro a g
  rw [expandedSquareValueRatExplicit_cast]
  exact expandedValue_unitBounds (k := k) (T := T) (d := d)
    (fun i g => (u i g : ℝ)) hsource
    ((expandedAgentCode n k T).symm a)
    ((expandedGoodCode n k T d).symm g)

/-- All raw-dual input properties for the particular parsed certificate. -/
theorem computedExpandedDual_of_actual_reply {n k T d : ℕ}
    (hA : 0 < expandedAgentCount n k T)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      (u i g : ℝ) = 0 ∨ (u i g : ℝ) = 1 / 2 ∨ (u i g : ℝ) = 1)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (hx : IsMatchingFractional (fun a g => (x a g : ℝ)))
    (primal : Fin (Fintype.card (CommonLPVar (expandedAgentCount n k T))) → ℚ)
    (dual : Fin (Fintype.card (CommonLPRow (expandedAgentCount n k T))) → ℚ)
    (hReply : readCertificate
      (Fintype.card (CommonLPRow (expandedAgentCount n k T)))
      (Fintype.card (CommonLPVar (expandedAgentCount n k T)))
      (Lax109476Proofs.RamUniformSolver.solve
        (encodeProgram (RationalCommonLP.program (expandedSquareValueRatExplicit (d := d) u) x))) =
          some (.optimal primal dual)) :
    IsComputedExpandedDual (d := d) hA u x dual := by
  let w := expandedSquareValueRatExplicit (k := k) (T := T) (d := d) u
  let α := weight dual
  let ξ := potential dual
  let p := minimalPriceRat hA w α ξ
  let s := slackRat w x α ξ p
  have hwCast : (fun a g => (w a g : ℝ)) =
      expandedSquareValueExplicit (d := d) (fun i g => (u i g : ℝ)) := by
    funext a g
    exact expandedSquareValueRatExplicit_cast (d := d) u a g
  obtain ⟨hα, hαsum, hξ, hp, hSupport, hsnonneg, hSum,
    hIdentical, hZero, hPrice⟩ :=
    RationalCommonLP.computedCommonDual_of_actual_reply hA w x
      (expandedRationalUnitBounds (k := k) (T := T) (d := d) u hsource) hx primal dual hReply
  refine ⟨hα, hαsum, hξ, hp, ?_, hsnonneg, ?_, ?_, ?_, hPrice⟩
  · simpa only [hwCast] using hSupport
  · simpa only [hwCast] using hSum
  · intro g h hColumns
    apply hIdentical g h
    intro a
    have hEq := hColumns a
    rw [← expandedSquareValueRatExplicit_cast (d := d) u a g,
      ← expandedSquareValueRatExplicit_cast (d := d) u a h] at hEq
    exact_mod_cast hEq
  · intro g hColumn
    apply hZero g
    intro a
    have h := hColumn a
    rw [← expandedSquareValueRatExplicit_cast (d := d) u a g] at h
    exact_mod_cast h

end FairDivision.FE.Hardness
