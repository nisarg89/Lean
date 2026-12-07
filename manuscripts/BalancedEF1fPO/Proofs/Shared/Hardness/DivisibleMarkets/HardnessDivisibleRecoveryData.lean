import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisiblePublicRelations
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedActualProjectedRecoveryTM2
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalValueFreshTM2

/-! The actual recovery data for a rational fractional allocation meeting
the robust source conditions. Exact PO and integral replication both pass
the canonical fractional allocation to the same LP calls. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.DivisibleRecoveryData

open FairDivision.Optimization DivisiblePublicRelations
open Lax109476Proofs.WordDecoding

structure Input (ζ:ℚ) where
  source : ExpandedRationalValueFreshTM2.Source
  classes : SourceClassCovered (fun i g=>(source.u i g:ℝ))
  zeroGood : ∃g:Fin source.n,∀i,(source.u i g:ℝ)=0
  chores : Bool
  allocation : Fin (expandedFixedAgentCount ζ source.n)→Fin (expandedFixedAgentCount ζ source.n)→ℚ
  pareto : IsMatchingPO
    (fun i g=>((if chores then choresTable ζ source.u else goodsTable ζ source.u) i g:ℝ))
    (fun i g=>(allocation i g:ℝ))
  fair : DivisiblePublicRelations.fair chores (fairnessError ζ)
    (fun i g=>((if chores then choresTable ζ source.u else goodsTable ζ source.u) i g:ℝ))
    (fun i g=>(allocation i g:ℝ))

/-- The solver accepts every fractional allocation satisfying the shared
robust source conditions. The word input contains only the two matrices. -/
structure RobustInput (ζ : ℚ) where
  source : ExpandedRationalValueFreshTM2.Source
  classes : SourceClassCovered (fun i g => (source.u i g : ℝ))
  zeroGood : ∃ g : Fin source.n, ∀ i, (source.u i g : ℝ) = 0
  allocation : Fin (expandedFixedAgentCount ζ source.n) → Fin (expandedFixedAgentCount ζ source.n) → ℚ
  robust : IsPolynomialExpandedRobustAllocation
    (expandedRationalDimension ζ) (expandedRationalInterpolation ζ)
    (expandedRationalCopyCoefficient ζ) source.n (fun i g => (source.u i g : ℝ)) (ζ : ℝ)
    (fun i g => (allocation i g : ℝ))

/-- The exact divisible frontend still derives its robust premise from
fractional PO and the original signed fairness guarantee. -/
def Input.toRobust {ζ : ℚ} (a : Input ζ) (hζ : 0 < ζ) : RobustInput ζ where
  source := a.source
  classes := a.classes
  zeroGood := a.zeroGood
  allocation := a.allocation
  robust := accepted_robust hζ a.source.positive a.source.u a.source.promise
    a.chores a.allocation a.pareto a.fair

namespace Robust

def words (ζ : ℚ) (a : RobustInput ζ) : List ℕ :=
  a.source.n :: (encodeRows a.source.u ++ encodeRows a.allocation)

def mathInput (ζ:ℚ) (a:RobustInput ζ):ActualExpandedRecoveryData.Input where
  n:=a.source.n
  k:=ComputedFixedRecovery.copies ζ a.source.n
  T:=expandedRationalInterpolation ζ
  d:=expandedRationalDimension ζ
  sourcePositive:=a.source.positive
  copiesPositive:=ComputedFixedRecovery.copies_pos ζ a.source.n
  u:=a.source.u
  sourceValues:=ComputedFixedRecovery.sourceValues_cast a.source.u a.source.promise
  x:=a.allocation
  matching:=a.robust.1
  rho:=expandedRationalRho ζ

theorem recover_correct {ζ : ℚ} (hζ : 0 < ζ) (a : RobustInput ζ) :
    ∃ q Z, computedSourceRecovery? (d := expandedRationalDimension ζ)
      (ActualExpandedRecoveryData.agents_pos (mathInput ζ a))
      (ComputedFixedRecovery.copies_pos ζ a.source.n) a.source.u a.allocation
      (expandedRationalRho ζ) = some (q, Z) ∧
    IsRestrictedApproxHZ (ζ : ℝ) (fun i g => (a.source.u i g : ℝ))
      (fun i g => (Z i g : ℝ)) (fun g => (q g : ℝ)) := by
  exact ComputedFixedRecovery.robust_correct hζ a.source.positive a.source.u a.source.promise
    a.classes a.zeroGood a.allocation a.robust

def successfulInput {ζ:ℚ} (hζ:0<ζ) (a:RobustInput ζ):ActualExpandedRecoveryData.SuccessfulInput :=
  ⟨mathInput ζ a,by obtain ⟨q,Z,h,_⟩:=recover_correct hζ a; exact ⟨q,Z,h⟩⟩

noncomputable def answerBits {ζ:ℚ} (hζ:0<ζ) (a:RobustInput ζ):List Bool:=
  ActualProjectedRecoveryTM2.answerBits (successfulInput hζ a)

theorem answer_sound {ζ:ℚ} (hζ:0<ζ) (a:RobustInput ζ):
    IsRestrictedHZAnswerWordFor ζ a.source.u (answerBits hζ a) := by
  let input := successfulInput hζ a
  let recovery := ActualExpandedRecoveryData.recoveryInput input
  let result := ActualTwoLPRecoveryTM2.result recovery
  refine ⟨result.1.market.1.allocation, result.1.alpha,
    decodeHZGridWitnessRational_rationalAnswer _ _, ?_⟩
  change IsRestrictedApproxHZ (ζ : ℝ) (fun i g => (a.source.u i g : ℝ))
    (fun i g => (result.1.market.1.allocation i g : ℝ))
    (fun g => ((ActualTwoLPRecoveryTM2.result recovery).1.alpha g : ℝ))
  rw [(ActualTwoLPRecoveryTM2.result_context recovery).2.1]
  exact ActualExpandedRecoveryData.correct input (ζ : ℝ) (recover_correct hζ a)

end Robust

noncomputable def answerBits {ζ : ℚ} (hζ : 0 < ζ) (a : Input ζ) : List Bool :=
  Robust.answerBits hζ (a.toRobust hζ)

theorem answer_sound {ζ : ℚ} (hζ : 0 < ζ) (a : Input ζ) :
    IsRestrictedHZAnswerWordFor ζ a.source.u (answerBits hζ a) :=
  Robust.answer_sound hζ (a.toRobust hζ)

end FairDivision.FE.Hardness.DivisibleRecoveryData
