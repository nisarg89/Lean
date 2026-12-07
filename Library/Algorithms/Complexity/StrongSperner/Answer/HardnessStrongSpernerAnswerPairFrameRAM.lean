import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicFrameSentinelNumericRAM
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicFrameSentinelRAMExecution
import Mathlib.Tactic

/-!
# Physical source/assignment framing for the StrongSperner answer writer

The public pair convention already used by the FE reduction stores a
self-delimiting source-length field followed by source and answer bits.
This fixed program reads that field and writes two ordinary natural
length cells around the unchanged source and assignment bits. No circuit,
assignment, or length is built into the program. Every pair is covered.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerPairFrameRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM CircuitSafeNatHeaderRAM
open HZAnswerFrameCopyRAM HZPublicFramePrefixCopyRAM

/-- Logical numeric input corresponding to the established public pair. -/
def inputWords (words : List Bool × List Bool) : List ℕ :=
  bitWords (offsetHZAnswerPairBits words)

/-- The precise natural-cell tape read by `initializeAnswer`, before its
ordinary outer RAM input-length cell is added by the simulator. -/
def outputWords (words : List Bool × List Bool) : List ℕ :=
  words.1.length :: bitWords words.1 ++
    (words.2.length :: bitWords words.2)

/-- Once the header is decoded, preserve both lengths and physically copy
both variable-length words, placing their lengths immediately before them. -/
def packSourceAssignment : Com :=
  .seq (.assign "pack.answer.count"
      (.sub (.var "input.remaining") (.var "graph.header.decoded")))
    (.seq (.write (.var "graph.header.decoded"))
      (.seq (.assign "pack.count" (.var "graph.header.decoded"))
        (.seq copyAnswerPayload
          (.seq (.write (.var "pack.answer.count"))
            (.seq (.assign "pack.count" (.var "pack.answer.count"))
              copyAnswerPayload)))))

/-- Exact copying after the public source-length header. The words may be
arbitrary; only the framing, rather than their contents, is used here. -/
theorem packSourceAssignment_spec (B : ℕ) (source answer : List Bool)
    (hB : 2 < B) (hSource : source.length < B)
    (hAnswer : answer.length < B) (hTotal : source.length + answer.length < B) :
    Spec B
      (fun σ => σ.vars "graph.header.decoded" = source.length ∧
        σ.vars "input.remaining" = source.length + answer.length ∧
        σ.inp = bitWords source ++ bitWords answer)
      packSourceAssignment
      (fun σ τ => τ.out = σ.out ++ outputWords (source, answer) ∧ τ.inp = [])
      (11 * (source.length + answer.length) + 24) := by
  intro σ ⟨hDecoded, hRemaining, hInput⟩
  have hOne : 1 < B := by omega
  have hRemEval : (Expr.var "input.remaining").evalB B σ =
      some (source.length + answer.length) := by
    rw [← hRemaining]
    apply evalB_var
    rwa [hRemaining]
  have hSrcEval : (Expr.var "graph.header.decoded").evalB B σ =
      some source.length := by
    rw [← hDecoded]
    apply evalB_var
    rwa [hDecoded]
  have hSub : (Expr.sub (.var "input.remaining") (.var "graph.header.decoded")).evalB B σ =
      some answer.length := by
    simpa only [Bop.apply_sub, Nat.add_sub_cancel_left] using
      evalB_bin (op := .sub) hRemEval hSrcEval
        (by simpa only [Bop.apply_sub, Nat.add_sub_cancel_left] using hAnswer)
  let a := σ.setVar "pack.answer.count" answer.length
  have rA : Run B (.assign "pack.answer.count"
      (.sub (.var "input.remaining") (.var "graph.header.decoded"))) σ a 4 := by
    simpa [a, Expr.size] using Run.assign hSub
  have hSourceA : a.vars "graph.header.decoded" = source.length := by
    simpa [a, Env.setVar] using hDecoded
  have eSourceA : (Expr.var "graph.header.decoded").evalB B a = some source.length := by
    rw [← hSourceA]
    apply evalB_var
    rwa [hSourceA]
  let b : Env := { a with out := a.out ++ [source.length] }
  have rB : Run B (.write (.var "graph.header.decoded")) a b 2 := by
    simpa [b, Expr.size] using Run.write eSourceA
  let c := b.setVar "pack.count" source.length
  have rC : Run B (.assign "pack.count" (.var "graph.header.decoded")) b c 2 := by
    have eSourceB : (Expr.var "graph.header.decoded").evalB B b = some source.length := eSourceA
    simpa [c, Expr.size] using Run.assign (x := "pack.count") eSourceB
  obtain ⟨d, rD, hOutD, hInD, _⟩ :=
    (copySourcePrefix_spec B source answer hOne hSource) c
      ⟨by simp [c, Env.setVar], by simpa [c, b, a, Env.setVar] using hInput⟩
  have hAnswerD : d.vars "pack.answer.count" = answer.length := by
    rw [rD.frame_var "pack.answer.count" (by decide)]
    simp [c, b, a, Env.setVar]
  have eAnswerD : (Expr.var "pack.answer.count").evalB B d = some answer.length := by
    rw [← hAnswerD]
    apply evalB_var
    rwa [hAnswerD]
  let e : Env := { d with out := d.out ++ [answer.length] }
  have rE : Run B (.write (.var "pack.answer.count")) d e 2 := by
    simpa [e, Expr.size] using Run.write eAnswerD
  let f := e.setVar "pack.count" answer.length
  have rF : Run B (.assign "pack.count" (.var "pack.answer.count")) e f 2 := by
    have eAnswerE : (Expr.var "pack.answer.count").evalB B e = some answer.length := eAnswerD
    simpa [f, Expr.size] using Run.assign (x := "pack.count") eAnswerE
  obtain ⟨τ, rG, hOutG, hInG, _⟩ :=
    (copyAnswerPayload_spec B answer hOne hAnswer) f
      ⟨by simp [f, Env.setVar], by simpa [f, e, Env.setVar] using hInD⟩
  refine ⟨τ, ?_, ?_, hInG⟩
  · unfold packSourceAssignment
    exact (rA.seq (rB.seq (rC.seq (rD.seq (rE.seq (rF.seq rG)))))).mono (by omega)
  · rw [hOutG]
    change (d.out ++ [answer.length]) ++ bitWords answer = _
    rw [hOutD]
    simp [outputWords, c, b, a, Env.setVar, List.append_assoc]

/-- The fixed public pair-to-natural-frame program. -/
def framePair : Com :=
  .seq startInput (.seq readSafeNatHeader packSourceAssignment)

/-- Exact operation count of the reused safe header reader and two copies. -/
def frameCost (words : List Bool × List Bool) : ℕ :=
  3 + ((100 * (Nat.size words.1.length + 1) + 14) +
    (44 * Nat.size words.1.length + 22) +
    (11 * (words.1.length + words.2.length) + 24))

/-- A single source execution covers every correctly paired input,
including arbitrary malformed source circuits and assignment words. -/
theorem framePair_spec (B : ℕ) (source answer : List Bool)
    (hB : 2 < B) (hBinary : 2 ^ (Nat.size source.length + 1) < B)
    (hInput : (inputWords (source, answer)).length < B) :
    Spec B
      (fun σ => σ.inp = (inputWords (source, answer)).length ::
        inputWords (source, answer) ∧ σ.InpBounded B)
      framePair
      (fun σ τ => τ.out = σ.out ++ outputWords (source, answer) ∧ τ.inp = [])
      (frameCost (source, answer)) := by
  let header := FairDivision.FE.lengthPrefixedNatBits source.length
  let tail := bitWords source ++ bitWords answer
  let x := inputWords (source, answer)
  have hSplit : x = bitWords header ++ tail := by
    simp [x, inputWords, offsetHZAnswerPairBits, pureFanoutAnswerPairBits,
      header, tail, bitWords, List.map_append, List.append_assoc]
  have hHeader : (bitWords header ++ tail).length < B := by
    rw [← hSplit]
    exact hInput
  have hTotal : source.length + answer.length < B := by
    have hh := hInput
    change x.length < B at hh
    rw [hSplit] at hh
    simp only [tail, List.length_append, bitWords, List.length_map] at hh
    omega
  have hSource : source.length < B := by omega
  have hAnswer : answer.length < B := by omega
  intro σ ⟨hIn, hBounded⟩
  obtain ⟨a, rA, hInA, hRemainA, hValidA, hBoundedA, _⟩ :=
    (startInput_spec B x (by omega)) σ ⟨hIn, hBounded⟩
  obtain ⟨b, rB, hDecodedB, hInB, hRemainB, _, _, hOutB⟩ :=
    (readSafeNatHeader_canonical B source.length tail hBinary
      (by simpa [header] using hHeader)) a
      ⟨by rw [hInA, hSplit], by rw [hRemainA, hSplit], hValidA, hBoundedA⟩
  obtain ⟨τ, rC, hOutC, hInC⟩ :=
    (packSourceAssignment_spec B source answer hB hSource hAnswer hTotal) b
      ⟨hDecodedB, by simpa [tail, bitWords] using hRemainB,
        by simpa [tail] using hInB⟩
  refine ⟨τ, ?_, ?_, hInC⟩
  · simpa [framePair, frameCost, Nat.add_assoc] using rA.seq (rB.seq rC)
  · rw [hOutC, hOutB, rA.out_eq (by decide)]

/-- The value bound has linear binary width in the physical input length. -/
def physicalWordBound (words : List Bool × List Bool) : ℕ :=
  2 ^ ((inputWords words).length + 10)

/-- Both lengths are bounded by the public pair word, even for empty words. -/
theorem inputWords_length (words : List Bool × List Bool) :
    (inputWords words).length = 2 * Nat.size words.1.length + 1 +
      words.1.length + words.2.length := by
  exact HZPublicFrameSentinelRAMExecution.inputWords_length words

theorem physical_bounds (words : List Bool × List Bool) :
    2 < physicalWordBound words ∧
    2 ^ (Nat.size words.1.length + 1) < physicalWordBound words ∧
    (inputWords words).length < physicalWordBound words := by
  let L := (inputWords words).length
  have hLength := inputWords_length words
  have hBinary : 2 ^ (Nat.size words.1.length + 1) < physicalWordBound words := by
    unfold physicalWordBound
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hLen : L < physicalWordBound words := by
    have hh : L + 10 < 2 ^ (L + 10) := Nat.lt_two_pow_self
    simpa [physicalWordBound, L] using (show L < 2 ^ (L + 10) by omega)
  have hTwo : 2 < physicalWordBound words := by
    have hh : (2 : ℕ) < 2 ^ 2 := by norm_num
    exact hh.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨hTwo, hBinary, hLen⟩

/-- Canonical zero-memory execution. No hidden source or answer bank is
present in the initial environment. -/
theorem initial_run (words : List Bool × List Bool) :
    ∃ τ, Run (physicalWordBound words) framePair
      (initEnv (fun _ => 0) ((inputWords words).length :: inputWords words)) τ
      (frameCost words) ∧ τ.out = outputWords words ∧ τ.inp = [] := by
  obtain ⟨hB, hBinary, hLen⟩ := physical_bounds words
  have hBounded : (initEnv (fun _ => 0)
      ((inputWords words).length :: inputWords words)).InpBounded
        (physicalWordBound words) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hLen
    · obtain ⟨b, _, hb⟩ := List.mem_map.mp hz
      rw [← hb]
      cases b <;> simp [bitWord] <;> omega
  obtain ⟨τ, hr, hout, hin⟩ :=
    (framePair_spec (physicalWordBound words) words.1 words.2 hB hBinary hLen)
      _ ⟨rfl, hBounded⟩
  exact ⟨τ, hr, by simpa [initEnv] using hout, hin⟩

/-- Linear source-level operation bound in the public pair length. -/
theorem frameCost_le_length (words : List Bool × List Bool) :
    frameCost words ≤ 500 * ((inputWords words).length + 1) := by
  have hh := inputWords_length words
  dsimp [frameCost]
  omega

end StrongSpernerAnswerPairFrameRAM
end FairDivision.FE.Hardness
