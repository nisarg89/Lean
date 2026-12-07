import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedComputedSourceRecovery
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedActualCommonPricesTM2
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedProjectionFreshInputRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedActualTwoLPRecoveryTM2
import Mathlib.Tactic

/-!
# Identifying the actual three-call recovery data

Every dual vector is the one read from the common-gain solver's actual
reply. Every source price and retained mass is the actual projection
of those prices. The two subsequent LP calls therefore compute exactly
the deterministic answer map whose correctness follows from the
manuscript's robust recovery argument.

This file contains semantic identifications, not a replacement argument
for the recovery theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ActualExpandedRecoveryData

open Lax109476.RationalEncoding
open RationalCommonLP SourceColumnLP SupportCorrectionLP

structure Input where
  n : ℕ
  k : ℕ
  T : ℕ
  d : ℕ
  sourcePositive : 0 < n
  copiesPositive : 0 < k
  u : Fin n → Fin n → ℚ
  sourceValues : ∀ i g, (u i g : ℝ) = 0 ∨ (u i g : ℝ) = 1 / 2 ∨ (u i g : ℝ) = 1
  x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ
  matching : IsMatchingFractional (fun i g => (x i g : ℝ))
  rho : ℚ

def agents (a : Input) := expandedAgentCount a.n a.k a.T

theorem agents_pos (a : Input) : 0 < agents a := by
  change 0 < 2 * a.k * a.n + interpolationCount a.n a.T
  have := Nat.mul_pos a.copiesPositive a.sourcePositive
  nlinarith

theorem source_nonnegative (a : Input) : ∀ i g, 0 ≤ a.u i g := by
  intro i g
  have h : (0 : ℝ) ≤ (a.u i g : ℝ) := by
    rcases a.sourceValues i g with h | h | h <;> rw [h] <;> norm_num
  exact_mod_cast h

def common (a : Input) : ActualCommonDualTM2.Input where
  market := ⟨⟨agents a, expandedSquareValueRatExplicit (d := a.d) a.u, a.x⟩, agents_pos a⟩
  unitValues := expandedRationalUnitBounds (k := a.k) (T := a.T) (d := a.d) a.u a.sourceValues
  matching := a.matching

noncomputable def projection (a : Input) : ProjectionFreshInputRAM.Input where
  n := a.n
  k := a.k
  T := a.T
  d := a.d
  sourcePositive := a.sourcePositive
  copiesPositive := a.copiesPositive
  u := a.u
  nonnegative := source_nonnegative a
  x := a.x
  p := ActualCommonPricesTM2.prices (common a)
  bmax := ActualCommonPricesTM2.maximumSpending (common a)
  rho := a.rho

noncomputable def data (a : Input) : ActualRecoveryCallTM2.Data :=
  ⟨ProjectionFreshInputRAM.result (projection a), source_nonnegative a⟩

/-- The Option program has exactly the two actual recovery calls after
the computed common dual, minimal-price scan, and source projection. -/
theorem computation_eq (a : Input) :
    computedSourceRecovery? (d := a.d) (agents_pos a) a.copiesPositive a.u a.x a.rho =
      (do
        let F ← solveColumn? (sourceAllowedBool a.u (data a).1.alpha)
          (data a).1.market.1.allocation (data a).1.alpha
          (RecoveryDataPortsRAM.capValue (data a).1)
        let Z ← solveCorrection? (sourceAllowedBool a.u (data a).1.alpha)
          F (correctionBudget F)
        pure ((data a).1.alpha, Z)) := by
  have hDual : actualCommonDual?
      (expandedSquareValueRatExplicit (k := a.k) (T := a.T) (d := a.d) a.u) a.x =
        some (ActualCommonDualTM2.actualReply (common a)).dual :=
    ActualCommonDualTM2.actualCommonDual_eq (common a)
  have hCap : RecoveryDataPortsRAM.capValue (data a).1 = 144 * a.d :=
    ProjectionFreshInputRAM.result_cap (projection a)
  rw [hCap]
  simp only [computedSourceRecovery?, hDual]
  rfl

/-- Success of the actual deterministic answer map supplies the
proof-only domain property for the two-call machine. -/
theorem succeeds_of_computed (a : Input)
    (h : ∃ q Z, computedSourceRecovery? (d := a.d) (agents_pos a)
      a.copiesPositive a.u a.x a.rho = some (q, Z)) :
    ActualTwoLPRecoveryTM2.Succeeds (data a) := by
  obtain ⟨q, Z, h⟩ := h
  rw [computation_eq] at h
  cases hF : solveColumn? (sourceAllowedBool a.u (data a).1.alpha)
      (data a).1.market.1.allocation (data a).1.alpha
      (RecoveryDataPortsRAM.capValue (data a).1) with
  | none => simp [hF] at h
  | some F =>
      cases hZ : solveCorrection? (sourceAllowedBool a.u (data a).1.alpha)
          F (correctionBudget F) with
      | none => simp [hF, hZ] at h
      | some Z' =>
          exact ⟨F, Z', hF, hZ⟩

/-- No recovered matrix is supplied on tape. Success is the conclusion
of the manuscript argument, erased before execution. -/
def SuccessfulInput := {a : Input // ∃ q Z,
  computedSourceRecovery? (d := a.d) (agents_pos a) a.copiesPositive a.u a.x a.rho = some (q, Z)}

noncomputable def recoveryInput (a : SuccessfulInput) : ActualTwoLPRecoveryTM2.Input :=
  ⟨data a.1, succeeds_of_computed a.1 a.2⟩

noncomputable def prices (a : SuccessfulInput) : Fin a.1.n → ℚ :=
  (data a.1).1.alpha

noncomputable def allocation (a : SuccessfulInput) : Fin a.1.n → Fin a.1.n → ℚ :=
  (ActualTwoLPRecoveryTM2.result (recoveryInput a)).1.market.1.allocation

/-- The concrete runtime's two particular replies reconstruct the
same pair returned by the deterministic mathematical answer function. -/
theorem actual_result (a : SuccessfulInput) :
    computedSourceRecovery? (d := a.1.d) (agents_pos a.1) a.1.copiesPositive
      a.1.u a.1.x a.1.rho = some (prices a, allocation a) := by
  rcases ActualTwoLPRecoveryTM2.actual_replies (recoveryInput a) with ⟨hF, hZ⟩
  let F := (ActualRecoveryCallTM2.outputData
    (ActualTwoLPRecoveryTM2.firstCall (recoveryInput a))).1.market.1.allocation
  have hColumn : solveColumn? (sourceAllowedBool a.1.u (data a.1).1.alpha)
      (data a.1).1.market.1.allocation (data a.1).1.alpha
      (RecoveryDataPortsRAM.capValue (data a.1).1) = some F := hF
  have hCorrection : solveCorrection? (sourceAllowedBool a.1.u (data a.1).1.alpha)
      F (correctionBudget F) = some (allocation a) := hZ
  rw [computation_eq, hColumn]
  change (solveCorrection? (sourceAllowedBool a.1.u (data a.1).1.alpha) F
    (correctionBudget F)).bind (fun Z => some ((data a.1).1.alpha, Z)) =
      some (prices a, allocation a)
  rw [hCorrection] <;> rfl

/-- Correctness of the Option answer transfers to the literal output of
the actual finite machine by uniqueness of an Option result. -/
theorem correct (a : SuccessfulInput) (ζ : ℝ)
    (h : ∃ q Z,
      computedSourceRecovery? (d := a.1.d) (agents_pos a.1) a.1.copiesPositive
        a.1.u a.1.x a.1.rho = some (q, Z) ∧
      IsRestrictedApproxHZ ζ (fun i g => (a.1.u i g : ℝ))
        (fun i g => (Z i g : ℝ)) (fun g => (q g : ℝ))) :
    IsRestrictedApproxHZ ζ (fun i g => (a.1.u i g : ℝ))
      (fun i g => (allocation a i g : ℝ)) (fun g => (prices a g : ℝ)) := by
  obtain ⟨q, Z, hComputed, hHZ⟩ := h
  have hPair := Option.some.inj ((actual_result a).symm.trans hComputed)
  have hq : prices a = q := congrArg Prod.fst hPair
  have hZ : allocation a = Z := congrArg Prod.snd hPair
  simpa only [hq, hZ] using hHZ

end FairDivision.FE.Hardness.ActualExpandedRecoveryData
