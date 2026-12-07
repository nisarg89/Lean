import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonDualPriceCap
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonDual
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedMaximumSpendingRAM
import ArithmeticPrograms.LinearProgramming.LaxCertificateDecoder
import Mathlib.Tactic

/-!
# Deterministic common-dual data from the actual solver word

The physical reader exposes the optimal certificate returned by the
fixed exact solver. This file specializes the existing normalized-dual
argument to that particular certificate. It makes the minimal prices
and slack data functions of the actual reply, preserving the
manuscript's proof and avoiding a second independent witness choice.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax109476.LinearProgram Lax109476.RationalCertificates
open Lax109476.RationalEncoding
open FairDivision.Optimization.LaxCertificateDecoder

/-- The dual vector literally decoded from the published solver reply. -/
noncomputable def actualCommonDual? {A : ℕ} (w x : Fin A → Fin A → ℚ) :
    Option (Fin (Fintype.card (CommonLPRow A)) → ℚ) :=
  match readCertificate (Fintype.card (CommonLPRow A)) (Fintype.card (CommonLPVar A))
    (Lax109476Proofs.RamUniformSolver.solve (encodeProgram (program w x))) with
  | some (.optimal _ dual) => some dual
  | _ => none

/-- Apply the existing normalized-dual proof to the exact optimal
certificate that was physically parsed. Determinism of the decoder
identifies the witnesses used by the two statements. -/
theorem normalized_commonDual_of_actual_reply {A : ℕ}
    (hA : 0 < A) (w x : Fin A → Fin A → ℚ)
    (hw : ∀ i g, 0 ≤ (w i g : ℝ) ∧ (w i g : ℝ) ≤ 1)
    (hx : IsMatchingFractional (fun i g => (x i g : ℝ)))
    (primal : Fin (Fintype.card (CommonLPVar A)) → ℚ)
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ)
    (hReply : readCertificate (Fintype.card (CommonLPRow A)) (Fintype.card (CommonLPVar A))
      (Lax109476Proofs.RamUniformSolver.solve (encodeProgram (program w x))) =
        some (.optimal primal dual)) :
    let α := weight dual
    let ξ := potential dual
    let p := minimalPriceRat hA w α ξ
    let s := slackRat w x α ξ p
    (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧ (∀ g, 0 ≤ p g) ∧
      (∀ i g, α i * w i g ≤ ξ i + p g) ∧
      ((∑ i : Fin A, s i : ℚ) : ℝ) ≤
        commonGainSup (fun i g => (w i g : ℝ)) (fun i g => (x i g : ℝ)) ∧
      (∀ g h, (∀ i, w i g = w i h) → p g = p h) ∧
      (∀ g, (∀ i, w i g = 0) → p g = 0) := by
  obtain ⟨primal₀, dual₀, α, ξ, p, s,
    hRead₀, hαdef, hξdef, hpdef, hsdef,
    hα, hαsum, hξ, hp, hSupport, hSum, hIdentical, hZero⟩ :=
    exists_rational_commonDual_normalized hA w x hw hx
  have hCertificate : (Certificate.optimal primal₀ dual₀ :
      Certificate (Fintype.card (CommonLPRow A)) (Fintype.card (CommonLPVar A))) =
        .optimal primal dual := Option.some.inj (hRead₀.symm.trans hReply)
  have hCoordinates : primal₀ = primal ∧ dual₀ = dual := by
    simpa using hCertificate
  obtain ⟨hPrimal, hDual⟩ := hCoordinates
  subst primal₀
  subst dual₀
  subst α
  subst ξ
  subst p
  have hSlack : s = slackRat w x (weight dual) (potential dual)
      (minimalPriceRat hA w (weight dual) (potential dual)) := funext hsdef
  subst s
  exact ⟨hα, hαsum, hξ, hp, hSupport, hSum, hIdentical, hZero⟩

/-- The manuscript's complete raw supporting-dual properties for a
specified actual solver dual. This predicate introduces no new witness data. -/
def IsComputedCommonDual {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℚ)
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ) : Prop :=
  let α := weight dual
  let ξ := potential dual
  let p := minimalPriceRat hA w α ξ
  let s := slackRat w x α ξ p
  (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧
    (∀ i, 0 ≤ ξ i) ∧ (∀ g, 0 ≤ p g) ∧
    IsMatchingPriceSupport (fun i g => (w i g : ℝ)) (fun i g => (x i g : ℝ))
      (fun i => (α i : ℝ)) (fun i => (ξ i : ℝ))
      (fun g => (p g : ℝ)) (fun i => (s i : ℝ)) ∧
    (∀ i, 0 ≤ s i) ∧
    ((∑ i : Fin A, s i : ℚ) : ℝ) =
      commonGainSup (fun i g => (w i g : ℝ)) (fun i g => (x i g : ℝ)) ∧
    (∀ g h, (∀ i, w i g = w i h) → p g = p h) ∧
    (∀ g, (∀ i, w i g = 0) → p g = 0) ∧
    (∀ m : ℚ, (∀ i, α i ≤ m) → ∀ g, p g ≤ m)

/-- The actual dual supports the same real market and has the same
slack total and price conventions as the manuscript's normalized dual. -/
theorem computedCommonDual_of_actual_reply {A : ℕ}
    (hA : 0 < A) (w x : Fin A → Fin A → ℚ)
    (hw : ∀ i g, 0 ≤ (w i g : ℝ) ∧ (w i g : ℝ) ≤ 1)
    (hx : IsMatchingFractional (fun i g => (x i g : ℝ)))
    (primal : Fin (Fintype.card (CommonLPVar A)) → ℚ)
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ)
    (hReply : readCertificate (Fintype.card (CommonLPRow A)) (Fintype.card (CommonLPVar A))
      (Lax109476Proofs.RamUniformSolver.solve (encodeProgram (program w x))) =
        some (.optimal primal dual)) :
    IsComputedCommonDual hA w x dual := by
  obtain ⟨hα, hαsum, hξ, hp, hSupport, hSum, hIdentical, hZero⟩ :=
    normalized_commonDual_of_actual_reply hA w x hw hx primal dual hReply
  let α := weight dual
  let ξ := potential dual
  let p := minimalPriceRat hA w α ξ
  let s := slackRat w x α ξ p
  have hSupportReal := rational_support_cast w x α ξ p s hSupport (fun _ => rfl)
  have hαReal : ∀ i, 0 ≤ (α i : ℝ) := by intro i; exact_mod_cast hα i
  have hαsumReal : (∑ i : Fin A, (α i : ℝ)) = 1 := by exact_mod_cast hαsum
  have hSumLower := commonGainSup_le_supportSlack hA
    (fun i g => (w i g : ℝ)) (fun i g => (x i g : ℝ)) hw hx
    (fun i => (α i : ℝ)) (fun i => (ξ i : ℝ))
    (fun g => (p g : ℝ)) (fun i => (s i : ℝ)) hαReal hαsumReal hSupportReal
  have hSumEq : ((∑ i : Fin A, s i : ℚ) : ℝ) =
      commonGainSup (fun i g => (w i g : ℝ)) (fun i g => (x i g : ℝ)) := by
    exact le_antisymm hSum (by simpa only [Rat.cast_sum] using hSumLower)
  have hSlack : ∀ i, 0 ≤ s i := by
    intro i
    have h := matchingPriceSupport_slack_nonneg
      (fun i g => (w i g : ℝ)) (fun i g => (x i g : ℝ))
      (fun i => (α i : ℝ)) (fun i => (ξ i : ℝ))
      (fun g => (p g : ℝ)) (fun i => (s i : ℝ)) hx hSupportReal i
    exact_mod_cast h
  refine ⟨hα, hαsum, hξ, hp, hSupportReal, hSlack, hSumEq, hIdentical, hZero, ?_⟩
  intro m hm g
  exact minimalPriceRat_le_weightBound hA w α ξ m
    (fun i g => by exact_mod_cast (hw i g).2) hα hξ hm g

/-- A deterministic decoder for the actual common-gain reply always
returns a dual satisfying these manuscript properties. -/
theorem actualCommonDual_spec {A : ℕ}
    (hA : 0 < A) (w x : Fin A → Fin A → ℚ)
    (hw : ∀ i g, 0 ≤ (w i g : ℝ) ∧ (w i g : ℝ) ≤ 1)
    (hx : IsMatchingFractional (fun i g => (x i g : ℝ))) :
    ∃ dual, actualCommonDual? w x = some dual ∧ IsComputedCommonDual hA w x dual := by
  obtain ⟨primal, dual, hRead, _⟩ := read_commonLP_optimal hA w x hw hx
  exact ⟨dual, by simp [actualCommonDual?, hRead],
    computedCommonDual_of_actual_reply hA w x hw hx primal dual hRead⟩

end RationalCommonLP
end FairDivision.FE.Hardness
