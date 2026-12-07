import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisibleRecoveryTM2
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCanonicalRationalSourceReaderTM2
import Algorithms.Complexity.BooleanCircuits.HardnessPublicAnswerPairData
import Algorithms.Complexity.WordPrograms.HardnessPublicNaturalFieldFP
import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnPublicFPCodecs
import ArithmeticPrograms.Machines.BooleanWordCodecsTM2
import Complexitylib.Classes.P.Range
import Complexitylib.Tactic.PolyTime
import FairDivision.Computation.Optimization.Convexity.TypedParallelCall
import ArithmeticPrograms.Machines.FiniteTM2Totalization
import Complexitylib.Interop.Mathlib.TM2.FP

/-! One actual total public answer map for both divisible target problems.
Both source utilities and the returned fractional matrix are read through
the actual public rational-table reader. The machine then executes the
shared direct fractional recovery and emits its actual rational HZ answer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.DivisiblePublicAnswerFP

open FairDivision.Optimization FiniteTM2 TM2HeterogeneousComposition
open DivisibleRecoveryData NaturalWordFrame
open Lax759944.BinaryWordEncoding Lax109476.RationalEncoding
open Complexity Complexity.Tactic.PolyTime
open BooleanWordCodecsTM2 LiteralBitEmitterRAM FairDivision.FE.SpernerKuhnPublicFPCodecs
open Lax109476Proofs.WordDecoding

noncomputable section

def sourceInput {ζ:ℚ} (a:RobustInput ζ):CanonicalRationalSourceReaderTM2.Input:=⟨a.source.n,a.source.u⟩

def allocationInput {ζ:ℚ} (a:RobustInput ζ):CanonicalRationalSourceReaderTM2.Input:=
  ⟨expandedFixedAgentCount ζ a.source.n,a.allocation⟩

def robustPair {ζ:ℚ} (a:RobustInput ζ):(List Bool × List Bool):=
  (FairDivision.FE.rationalInstanceBits a.source.u,FairDivision.FE.rationalInstanceBits a.allocation)

def robustInputBits {ζ:ℚ} (a:RobustInput ζ):List Bool:=offsetHZAnswerPairBits (robustPair a)

/-- The existing compact pair tape stores one source length, followed by
both bit streams written as natural zeroes and ones. -/
def compactWords {ζ : ℚ} (a : RobustInput ζ) : List ℕ :=
  let p := robustPair a
  p.1.length :: bitWords p.1 ++ bitWords p.2

private def symbolCells (bits : List Bool) : List Bool := encodeSymbols (encode (bitWords bits))

private theorem symbolCells_mem_FP : symbolCells ∈ FP := by
  let G : List Bool → List Bool := fun z =>
    if (pairFst z).getD (pairSnd z).length false then numberCode 1 else numberCode 0
  have hIndex : UnaryFn (fun z : List Bool => (pairSnd z).length) :=
    UnaryFn.length Cobham.sndBlock_mem_FP
  have hBit : FPPred (fun z : List Bool => (pairFst z).getD (pairSnd z).length false = true) :=
    FPPred.getBit Cobham.fstBlock_mem_FP hIndex
  have hG : G ∈ FP := by unfold G; polytime
  refine mem_FP_of_eq (flatMap_range_mem_FP hG (UnaryFn.length id_mem_FP).mem_FP) ?_
  intro bits
  simp only [G, List.length_replicate, pairFst_pair, pairSnd_pair]
  have hBits : (List.range bits.length).map (fun i => bits.getD i false) = bits := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp [List.getElem?_eq_getElem hi₂]
  change ((List.range bits.length).flatMap fun i =>
      if bits.getD i false then numberCode 1 else numberCode 0) = symbolCells bits
  rw [← List.flatMap_map (fun i => bits.getD i false)
    (fun b : Bool => if b then numberCode 1 else numberCode 0), hBits]
  clear hBits
  induction bits with
  | nil => rfl
  | cons b bits ih =>
      rw [List.flatMap_cons, ih]
      unfold symbolCells
      simp only [bitWords, List.map_cons, encode, encodeSymbols, List.flatMap_append, List.flatMap_cons]
      cases b <;> simp [bitWord, numberCode_eq, encode, encodeSymbols]

private def publicLength (bits : List Bool) : ℕ :=
  PublicNaturalFieldFP.readCapped List.length id bits

private def compactBits (bits : List Bool) : List Bool :=
  numberCode (publicLength bits) ++ symbolCells (PublicNaturalFieldFP.skip bits)

private theorem compactBits_mem_FP : compactBits ∈ FP :=
  Cobham.appendFn_mem_FP
    (numberCode_mem_FP (PublicNaturalFieldFP.readCapped_unary (UnaryFn.length id_mem_FP) id_mem_FP))
    (mem_FP_comp PublicNaturalFieldFP.skip_mem_FP symbolCells_mem_FP)

private theorem compactBits_on_input {ζ : ℚ} (a : RobustInput ζ) :
    compactBits (robustInputBits a) = encodeSymbols (encode (compactWords a)) := by
  let p := robustPair a
  have hParse : FairDivision.FE.decodeLengthPrefixedNatPrefix (robustInputBits a) =
      some (p.1.length, p.1 ++ p.2) := by
    change FairDivision.FE.decodeLengthPrefixedNatPrefix
      (FairDivision.FE.lengthPrefixedNatBits p.1.length ++ p.1 ++ p.2) = _
    rw [List.append_assoc, FairDivision.FE.decodeLengthPrefixedNatPrefix_append]
  have hLength : publicLength (robustInputBits a) = p.1.length := by
    have hd : publicLength (robustInputBits a) = _ := PublicNaturalFieldFP.readCapped_success List.length id
      (robustInputBits a) p.1.length (p.1 ++ p.2) hParse
    have hb : p.1.length ≤ (robustInputBits a).length := by
      change p.1.length ≤ (FairDivision.FE.lengthPrefixedNatBits p.1.length ++ p.1 ++ p.2).length
      simp only [List.length_append]
      omega
    exact hd.trans (min_eq_left hb)
  have hSkip : PublicNaturalFieldFP.skip (robustInputBits a) = p.1 ++ p.2 := by
    change PublicNaturalFieldFP.skip (FairDivision.FE.lengthPrefixedNatBits p.1.length ++ p.1 ++ p.2) = _
    simp only [List.append_assoc, PublicNaturalFieldFP.skip_encoded]
  unfold compactBits
  rw [hLength, hSkip]
  change numberCode p.1.length ++ encodeSymbols (encode (bitWords (p.1 ++ p.2))) =
    encodeSymbols (encode (p.1.length :: bitWords p.1 ++ bitWords p.2))
  simp only [numberCode_eq, bitWords, List.map_append, encode, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, encodeSymbols, List.flatMap_append, List.append_assoc]


def parsedWords {ζ:ℚ} (a:RobustInput ζ):List ℕ:=
  CanonicalRationalSourceReaderTM2.outputWords (sourceInput a)++
    CanonicalRationalSourceReaderTM2.outputWords (allocationInput a)

def sourcePlan:Plan:=[.emitSlice (.literal 1) (.cell 0)]

def allocationPlan:Plan:=[.emitSlice (.add (.literal 1) (.cell 0))
  (.sub .length (.add (.literal 1) (.cell 0)))]

def ordinaryPlan:Plan:=
  let sourceEnd:=.add (.literal 1) (.mul (.literal 3) (.mul (.cell 0) (.cell 0)))
  [.emitSlice (.literal 0) sourceEnd,
    .emitSlice (.add sourceEnd (.literal 1)) (.sub .length (.add sourceEnd (.literal 1)))]

private theorem source_finitePolytime (ζ:ℚ):FinitePolytime
    (fun a:RobustInput ζ=>encode (compactWords a)) encode
    (fun a=>CanonicalRationalSourceReaderTM2.outputWords (sourceInput a)) := by
  have hp:FinitePolytime (fun a:RobustInput ζ=>encode (compactWords a))
      (fun a:CanonicalRationalSourceReaderTM2.Input=>encode (CanonicalRationalSourceReaderTM2.inputWords a)) sourceInput:=by
    apply NaturalWordFrame.finitePolytime_of_valid _ _ _ sourcePlan
    · intro a
      simp [sourcePlan, Valid, Piece.Valid, Expr.eval, compactWords, robustPair, bitWords] <;> omega
    · intro a
      let p := robustPair a
      simp only [sourcePlan, output_cons, output_nil, Piece.output, List.append_nil]
      change (bitWords p.1 ++ bitWords p.2).take p.1.length = bitWords p.1
      exact List.take_left' (by simp [bitWords])
  exact PolytimeDomainTransport.finiteChangeOutput
    (LaxFiniteSubstitution.comp hp CanonicalRationalSourceReaderTM2.numeric_finitePolytime) (fun _=>rfl)

private theorem allocation_finitePolytime (ζ:ℚ):FinitePolytime
    (fun a:RobustInput ζ=>encode (compactWords a)) encode
    (fun a=>CanonicalRationalSourceReaderTM2.outputWords (allocationInput a)) := by
  have hp:FinitePolytime (fun a:RobustInput ζ=>encode (compactWords a))
      (fun a:CanonicalRationalSourceReaderTM2.Input=>encode (CanonicalRationalSourceReaderTM2.inputWords a)) allocationInput:=by
    apply NaturalWordFrame.finitePolytime_of_valid _ _ _ allocationPlan
    · intro a
      simp [allocationPlan, Valid, Piece.Valid, Expr.eval, compactWords, robustPair, bitWords] <;> omega
    · intro a
      let p := robustPair a
      let pre := p.1.length :: bitWords p.1
      let post := bitWords p.2
      have hPre : pre.length = 1 + p.1.length := by simp [pre, bitWords, Nat.add_comm]
      simp only [allocationPlan, output_cons, output_nil, Piece.output, List.append_nil]
      change ((pre ++ post).drop (1 + p.1.length)).take ((pre ++ post).length - (1 + p.1.length)) = post
      rw [← hPre, List.drop_left, List.length_append, Nat.add_sub_cancel_left]
      simp
  exact PolytimeDomainTransport.finiteChangeOutput
    (LaxFiniteSubstitution.comp hp CanonicalRationalSourceReaderTM2.numeric_finitePolytime) (fun _=>rfl)

private theorem ordinary_finitePolytime (ζ:ℚ):FinitePolytime
    (fun a:RobustInput ζ=>encode (compactWords a))
    (fun a=>encode (DivisibleRecoveryData.Robust.words ζ a)) (id:RobustInput ζ→RobustInput ζ) := by
  have hPair:=TypedParallelCall.finitePolytime_words compactWords _ _
    (source_finitePolytime ζ) (allocation_finitePolytime ζ)
  have hPairTyped:FinitePolytime (fun a:RobustInput ζ=>encode (compactWords a))
      (fun a:RobustInput ζ=>encode (parsedWords a)) (id:RobustInput ζ→RobustInput ζ):=
    PolytimeDomainTransport.finiteChangeOutput hPair (fun _=>rfl)
  have hFrame:FinitePolytime (fun a:RobustInput ζ=>encode (parsedWords a))
      (fun a=>encode (DivisibleRecoveryData.Robust.words ζ a)) (id:RobustInput ζ→RobustInput ζ):=by
    apply NaturalWordFrame.finitePolytime_of_valid parsedWords (DivisibleRecoveryData.Robust.words ζ) id ordinaryPlan
    · intro a; simp [ordinaryPlan,Valid,Piece.Valid,Expr.eval,parsedWords,sourceInput,allocationInput,
        CanonicalRationalSourceReaderTM2.outputWords,Lax109476Proofs.WordDecoding.encodeRows_length,
        Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] <;> omega
    · intro a
      let pre := CanonicalRationalSourceReaderTM2.outputWords (sourceInput a)
      let m := expandedFixedAgentCount ζ a.source.n
      let post := encodeRows a.allocation
      let xs := parsedWords a
      have hPre : pre.length = 1 + 3 * (a.source.n * a.source.n) := by
        simp [pre, sourceInput, CanonicalRationalSourceReaderTM2.outputWords, encodeRows_length,
          Nat.mul_assoc, Nat.add_comm]
      have hn : xs.getD 0 0 = a.source.n := rfl
      have hSplit : xs = pre ++ [m] ++ post := by
        change xs = pre ++ [m] ++ post
        simp only [List.append_assoc, List.singleton_append]
        rfl
      have hTake : xs.take pre.length = pre := by rw [hSplit, List.append_assoc, List.take_left]
      have hDrop : xs.drop (pre.length + 1) = post := by
        have hLen : (pre ++ [m]).length = pre.length + 1 := by simp
        rw [hSplit, ← hLen, List.drop_left]
      have hRest : xs.length - (pre.length + 1) = post.length := by
        rw [hSplit]
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel_left]
      change output ordinaryPlan xs = pre ++ post
      simp only [ordinaryPlan, output_cons, output_nil, Piece.output, Expr.eval, hn, ← hPre,
        List.drop_zero, hTake, hDrop, hRest, List.take_length, List.append_nil]
  simpa [Function.comp_apply,parsedWords] using LaxFiniteSubstitution.comp hPairTyped hFrame

/-- The typed fractional answer computer starts on the actual canonical
compact tape and sends its two decoded tables to the same three LP calls. -/
theorem typed_finitePolytime {ζ : ℚ} (hζ : 0 < ζ) : FinitePolytime
    (fun a : RobustInput ζ => encode (compactWords a)) (id : List Bool → List Bool)
    (DivisibleRecoveryData.Robust.answerBits hζ) := by
  have h := finite_comp (ordinary_finitePolytime ζ) (DivisibleRecoveryTM2.finitePolytime hζ)
  exact h

def computer {ζ : ℚ} (hζ : 0 < ζ) := Classical.choice (typed_finitePolytime hζ)

def answerBits {ζ : ℚ} (hζ : 0 < ζ) : List Bool → List Bool :=
  FiniteTM2Totalization.total (computer hζ) ∘ decodeSymbols ∘ compactBits

theorem answer_mem_FP {ζ : ℚ} (hζ : 0 < ζ) : answerBits hζ ∈ FP := by
  have h := finite_comp decodeSymbols_finitePolytime
    (FiniteTM2Totalization.total_finitePolytime (computer hζ))
  obtain ⟨M⟩ := h
  letI : ∀ k, Fintype (M.tm.Γ k) := M.workingAlphabetFinite
  exact mem_FP_comp compactBits_mem_FP (Complexity.MathlibTM2.mem_FP M.toTM2ComputableInPolyTime)

theorem answer_on_robust_typed {ζ : ℚ} (hζ : 0 < ζ) (a : RobustInput ζ) :
    answerBits hζ (robustInputBits a) = DivisibleRecoveryData.Robust.answerBits hζ a := by
  simp [answerBits, compactBits_on_input, decodeSymbols_encode, FiniteTM2Totalization.total_agreement]

/-- The existing exact-PO frontend uses the same framed public word. -/
def publicPair {ζ : ℚ} (a : Input ζ) : (List Bool × List Bool) :=
  (FairDivision.FE.rationalInstanceBits a.source.u, FairDivision.FE.rationalInstanceBits a.allocation)

def inputBits {ζ : ℚ} (a : Input ζ) : List Bool := offsetHZAnswerPairBits (publicPair a)

theorem answer_on_typed {ζ : ℚ} (hζ : 0 < ζ) (a : Input ζ) :
    answerBits hζ (inputBits a) = DivisibleRecoveryData.answerBits hζ a :=
  answer_on_robust_typed hζ (a.toRobust hζ)

/-- The public decoder works for every canonical allocation with the source
lemma's feasibility, additive envy, and common-gain guarantees. -/
theorem every_robust_answer_sound {ζ : ℚ} (hζ : 0 < ζ) {n : ℕ} (u : Fin n → Fin n → ℚ)
    (hP : RestrictedHZThreeValuePromise u)
    (x : Fin (expandedFixedAgentCount ζ n) → Fin (expandedFixedAgentCount ζ n) → ℚ)
    (hRobust : IsPolynomialExpandedRobustAllocation
      (expandedRationalDimension ζ) (expandedRationalInterpolation ζ)
      (expandedRationalCopyCoefficient ζ) n (fun i g => (u i g : ℝ)) (ζ : ℝ)
      (fun i g => (x i g : ℝ))) :
    IsRestrictedHZAnswerWordFor ζ u (answerBits hζ (offsetHZAnswerPairBits
      (FairDivision.FE.rationalInstanceBits u, FairDivision.FE.rationalInstanceBits x))) := by
  let a : RobustInput ζ := {
    source := ⟨n, hP.1, u, hP.2.1⟩
    classes := hP.2.2.1
    zeroGood := by
      obtain ⟨g, hg⟩ := hP.2.2.2.2
      exact ⟨g, fun i => by exact_mod_cast hg i⟩
    allocation := x
    robust := hRobust }
  simpa only [← answer_on_robust_typed hζ a, robustInputBits, robustPair, a] using
    DivisibleRecoveryData.Robust.answer_sound hζ a

/-- Every accepted square fractional output is processed by this same actual
answer function. Canonical rational matrix words are the stated witness codec. -/
theorem every_answer_sound {ζ:ℚ} (hζ:0<ζ) {n:ℕ} (u:Fin n→Fin n→ℚ)
    (hP:RestrictedHZThreeValuePromise u) (chores:Bool) (answer:List Bool)
    (hAccepted:DivisiblePublicRelations.accepted chores (DivisiblePublicRelations.fairnessError ζ)
      (FairDivision.FE.rationalInstanceBits (if chores then DivisiblePublicRelations.choresTable ζ u
        else DivisiblePublicRelations.goodsTable ζ u)) answer):
    IsRestrictedHZAnswerWordFor ζ u
      (answerBits hζ (offsetHZAnswerPairBits (FairDivision.FE.rationalInstanceBits u,answer))) := by
  obtain ⟨x, rfl, hPO, hFair⟩ := (DivisiblePublicRelations.accepted_on_table
    (expandedFixedAgentCount_pos ζ hP.1) _ chores _ answer).mp hAccepted
  exact every_robust_answer_sound hζ u hP x (DivisiblePublicRelations.accepted_robust hζ hP.1
    u hP.2.1 chores x hPO hFair)

end

end FairDivision.FE.Hardness.DivisiblePublicAnswerFP
