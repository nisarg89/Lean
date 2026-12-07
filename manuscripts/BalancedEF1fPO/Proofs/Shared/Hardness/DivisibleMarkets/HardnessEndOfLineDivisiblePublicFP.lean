import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisibleSourceTM2
import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisiblePublicAnswerFP
import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisibleSquarePromises
import FairDivision.Markets.HyllandZeckhauser.Reduction.HardnessEndOfLineRestrictedHZPublicFP
import Algorithms.Complexity.BooleanCircuits.HardnessPublicAnswerPairFP
import GameTheoryComplexity.PPAD

/-!
# Intrinsic public PPAD hardness of divisible goods and chores

The instance map writes a square fixed-integer-alphabet market. The answer
map reads the actual returned rational fractional allocation and executes
all three recovery LPs, then the actual EOL decoder. Pareto comparisons
range over all unit-row/unit-column fractional matrices. Neither integral
rounding nor the copied-item transfer occurs in this reduction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineDivisiblePublicFP

open Complexity GameTheory.Complexity GameTheory.Complexity.Backend
open DivisiblePublicRelations ExpandedPublicSourcePromises

abbrev Word:=List Bool

noncomputable section

def targetError:ℚ:=EndOfLineRestrictedHZPublicFP.targetError

theorem targetError_pos:0<targetError:=claimThreeReleaseScale.claimThreeTargetError_accuracy.1

def alphabetScale:ℕ:=expandedRationalInterpolation targetError

def fairnessError:ℝ:=DivisiblePublicRelations.fairnessError targetError

def sourceBits (chores:Bool):Word→Word:=DivisibleSourceTM2.sourceBits chores targetError ∘
  EndOfLineRestrictedHZPublicFP.sourceBits

def recoveredHZ (z:Word):Word:=DivisiblePublicAnswerFP.answerBits targetError_pos
  (PublicAnswerPairFP.withSource EndOfLineRestrictedHZPublicFP.sourceBits z)

/-- One actual total decoder serves both fractional target relations. -/
def answerBits : Word → Word :=
  EndOfLineRestrictedHZPublicFP.answerBits ∘
    (fun z => pair (pairFst z) (recoveredHZ z))

theorem source_mem_FP (chores:Bool):sourceBits chores∈FP:=
  mem_FP_comp EndOfLineRestrictedHZPublicFP.source_mem_FP (DivisibleSourceTM2.source_mem_FP chores targetError)

theorem recoveredHZ_mem_FP:recoveredHZ∈FP:=mem_FP_comp
  (PublicAnswerPairFP.withSource_mem_FP EndOfLineRestrictedHZPublicFP.source_mem_FP)
  (DivisiblePublicAnswerFP.answer_mem_FP targetError_pos)

theorem answer_mem_FP : answerBits ∈ FP := by
  unfold answerBits
  exact mem_FP_comp (mem_FP_pair (a := pairFst) (b := recoveredHZ)
    pairFst_mem_FP recoveredHZ_mem_FP) EndOfLineRestrictedHZPublicFP.answer_mem_FP

def answer (v:Fin 2→Word):Word:=answerBits (pair (v 0) (v 1))

theorem answer_mem_FPn : Cobham.FPn answer :=
  PublicAnswerPairFP.paired_mem_FPn answer_mem_FP

def relation (chores:Bool):Word→Word→Prop:=
  if chores then DivisiblePublicRelations.choresEF alphabetScale fairnessError
  else DivisiblePublicRelations.goodsEF alphabetScale fairnessError

/-- The entire square table has at most three integer values per row, all
in the same fixed positive or negative interval, independently of size. -/
theorem table_promises {n:ℕ} (u:Fin n→Fin n→ℚ) (hP:RestrictedHZThreeValuePromise u):
    PositiveIntegerThreeValueWord alphabetScale
      (FairDivision.FE.rationalInstanceBits (goodsTable targetError u)) ∧
    NegativeIntegerThreeValueWord alphabetScale
      (FairDivision.FE.rationalInstanceBits (choresTable targetError u)) := by
  exact DivisiblePublicRelations.table_promises targetError u hP

private theorem source_on_restricted_table (chores : Bool) (input : Word) {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (hWord : EndOfLineRestrictedHZPublicFP.sourceBits input = FairDivision.FE.rationalInstanceBits u)
    (hP : RestrictedHZThreeValuePromise u) :
    sourceBits chores input = FairDivision.FE.rationalInstanceBits
      (if chores then choresTable targetError u else goodsTable targetError u) := by
  let a : DivisibleSourceTM2.Input := ⟨n, u, hP.2.1⟩
  have hOutput := DivisibleSourceTM2.source_on_canonical chores targetError a
  cases chores <;>
    simpa [sourceBits, Function.comp_apply, hWord, DivisibleSourceTM2.inputBits,
      DivisibleSourceTM2.outputBits, DivisibleSourceTM2.goodsBits,
      DivisibleSourceTM2.choresBits, a] using hOutput

/-- Every original EOL word produces the promised intrinsic square market,
including the typed invalid-source fallback in the upstream field source. -/
theorem source_promises (input:Word):
    PositiveIntegerThreeValueWord alphabetScale (sourceBits false input) ∧
    NegativeIntegerThreeValueWord alphabetScale (sourceBits true input) := by
  obtain ⟨n,u,hWord,hP⟩:=EndOfLineRestrictedHZPublicFP.source_promise input
  rw [source_on_restricted_table false input u hWord hP,
    source_on_restricted_table true input u hWord hP]
  exact table_promises u hP

theorem every_answer_sound (chores:Bool) (input target:Word)
    (hTarget:relation chores (sourceBits chores input) target):
    endOfLineRelation input (answer ![input,target]) := by
  obtain ⟨n,u,hWord,hP⟩:=EndOfLineRestrictedHZPublicFP.source_promise input
  have hSource := source_on_restricted_table chores input u hWord hP
  have hAccepted:DivisiblePublicRelations.accepted chores fairnessError
      (FairDivision.FE.rationalInstanceBits
        (if chores then choresTable targetError u else goodsTable targetError u)) target:=by
    cases chores <;> simpa [relation,DivisiblePublicRelations.goodsEF,DivisiblePublicRelations.choresEF,hSource] using hTarget.2
  have hHZ:=DivisiblePublicAnswerFP.every_answer_sound targetError_pos u hP chores target hAccepted
  have hRelation:restrictedHZThreeValueWordRelation targetError
      (EndOfLineRestrictedHZPublicFP.sourceBits input) (recoveredHZ (pair input target)):=by
    refine ⟨n,u,?_,hP,?_⟩
    · rw [hWord]
      simpa using FairDivision.FE.decodeRationalInstancePrefix_append u []
    · simpa [recoveredHZ,PublicAnswerPairFP.withSource,hWord] using hHZ
  simpa [answer,answerBits,EndOfLineRestrictedHZPublicFP.answer] using
    EndOfLineRestrictedHZPublicFP.every_answer_sound input (recoveredHZ (pair input target)) hRelation

/-- Actual source/answer FP reduction from the imported canonical EOL problem. -/
def reduction (chores:Bool):SearchReduction endOfLineRelation (relation chores) where
  instanceMap:=sourceBits chores
  instanceMap_mem_FP:=source_mem_FP chores
  decode:=answer
  decode_mem_FPn:=answer_mem_FPn
  sound:=every_answer_sound chores

theorem relation_PPADHard (chores:Bool):PPADHard (relation chores) := by
  intro R hR
  obtain ⟨upstream⟩:=endOfLineRelation_PPADHard R hR
  exact ⟨upstream.trans (reduction chores)⟩

/-- Manuscript `thm:divisible-hardness`: balanced fractional exact PO and
fixed-factor approximate EF are PPAD-hard for both strict goods and strict
chores, with at most three integer values per row in a fixed finite alphabet. -/
theorem divisible_goods_and_chores_PPADHard:
    ∃ε:ℝ,∃T:ℕ,0<ε ∧ 0<T ∧
      PPADHard (DivisiblePublicRelations.goodsEF T ε) ∧
      PPADHard (DivisiblePublicRelations.choresEF T ε) := by
  exact ⟨fairnessError,alphabetScale,DivisiblePublicRelations.fairnessError_pos targetError_pos,
    expandedRationalInterpolation_pos targetError,relation_PPADHard false,relation_PPADHard true⟩


/-- The actual divisible source is square, not merely divisible in its item
count. This excludes the nonsquare off-promise inputs from public validity. -/
theorem source_square (chores : Bool) (input : Word) :
    DivisiblePublicRelations.squareWord (sourceBits chores input) := by
  obtain ⟨n, u, hWord, hP⟩ := EndOfLineRestrictedHZPublicFP.source_promise input
  exact ⟨expandedFixedAgentCount targetError n,
    expandedFixedAgentCount_pos targetError hP.1,
    (if chores then choresTable targetError u else goodsTable targetError u),
    source_on_restricted_table chores input u hWord hP⟩

def publicValid (chores : Bool) : Word → Prop :=
  if chores then DivisiblePublicRelations.choresValid alphabetScale fairnessError
  else DivisiblePublicRelations.goodsValid alphabetScale fairnessError

def publicRelation (chores : Bool) : Word → Word → Prop :=
  FairDivision.Optimization.PromiseTotalization.totalize (publicValid chores) (relation chores)

theorem public_source_valid (chores : Bool) (input : Word) :
    publicValid chores (sourceBits chores input) := by
  have hT : 0 < alphabetScale := expandedRationalInterpolation_pos targetError
  have hε : 0 ≤ fairnessError :=
    (DivisiblePublicRelations.fairnessError_pos targetError_pos).le
  have hPromise := source_promises input
  cases chores
  · exact ⟨hT, hε, hPromise.1, source_square false input⟩
  · exact ⟨hT, hε, hPromise.2, source_square true input⟩

def publicReduction (chores : Bool) :
    SearchReduction endOfLineRelation (publicRelation chores) :=
  (reduction chores).totalize (valid := publicValid chores) (public_source_valid chores)

theorem public_relation_PPADHard (chores : Bool) : PPADHard (publicRelation chores) := by
  intro R hR
  obtain ⟨upstream⟩ := endOfLineRelation_PPADHard R hR
  exact ⟨upstream.trans (publicReduction chores)⟩

/-- Totalized public targets; the valid branch is the same unit-row/column
rational allocation and exact real PO problem used above. -/
theorem divisible_public_goods_and_chores_PPADHard :
    ∃ ε : ℝ, ∃ T : ℕ, 0 < ε ∧ 0 < T ∧
      PPADHard (DivisiblePublicRelations.publicGoodsEF T ε) ∧
      PPADHard (DivisiblePublicRelations.publicChoresEF T ε) := by
  exact ⟨fairnessError, alphabetScale,
    DivisiblePublicRelations.fairnessError_pos targetError_pos,
    expandedRationalInterpolation_pos targetError,
    public_relation_PPADHard false, public_relation_PPADHard true⟩

end

end FairDivision.FE.Hardness.EndOfLineDivisiblePublicFP
