import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeBinaryStepRAM
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketBinaryGraphHeaderLoopRAM
import Mathlib.Tactic

/-!
# Counted safe binary reader for public circuit dimensions

The fixed loop reads exactly the unary count's number of binary words.
This module establishes exact low-endian decoding on canonical Boolean
bodies, while carrying the physical remaining-length and validity
registers needed by the later total-input proof.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeBinaryLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphBinaryHeaderLoopRAM
open CircuitSafeBinaryStepRAM
open HZBinaryTrackUpdateRAM LiteralBitEmitterRAM

def readSafeBinaryHeaderLoop : Com :=
  .while (.lt (.var "graph.header.i")
    (.var "graph.header.len"))
    readSafeBinaryHeaderBit

theorem readSafeBinaryHeaderLoop_canonical
    (B i : ℕ) (st : BinaryScanState)
    (bits : List Bool) (tail : List ℕ) (σ : Env)
    (hB : 2 < B)
    (hcountB : i + bits.length < B)
    (hinputB :
      (bitWords bits ++ tail).length < B)
    (htrackFit : AllHeaderPrefixesFit B st bits)
    (hi : σ.vars "graph.header.i" = i)
    (hlen :
      σ.vars "graph.header.len" = i + bits.length)
    (htrack :
      RepresentsTrack "graph.header" st σ)
    (hin : σ.inp = bitWords bits ++ tail)
    (hremaining :
      σ.vars "input.remaining" =
        (bitWords bits ++ tail).length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B readSafeBinaryHeaderLoop σ τ
      (44 * bits.length + 4) ∧
      τ.vars "graph.header.i" = i + bits.length ∧
      τ.vars "graph.header.len" = i + bits.length ∧
      RepresentsTrack "graph.header"
        (bits.foldl binaryScanStep st) τ ∧
      τ.inp = tail ∧
      τ.vars "input.remaining" = tail.length ∧
      τ.vars "input.valid" = 1 ∧
      τ.InpBounded B ∧ τ.out = σ.out := by
  induction bits generalizing i st σ with
  | nil =>
      have hcond :
          (Cond.lt (.var "graph.header.i")
            (.var "graph.header.len")).evalB B σ =
              some false := by
        simpa [hi, hlen] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ)
              (x := "graph.header.i")
              (by simpa [hi] using hcountB))
            (evalB_var (B := B) (σ := σ)
              (x := "graph.header.len")
              (by simpa [hlen] using hcountB)))
      have hrStop : Run B readSafeBinaryHeaderLoop σ σ 4 := by
        simpa [readSafeBinaryHeaderLoop,
          Cond.size, Expr.size] using
          (Run.while_false
            (c := readSafeBinaryHeaderBit) hcond)
      refine ⟨σ, by simpa using hrStop,
        by simpa using hi, by simpa using hlen,
        by simpa using htrack,
        by simpa [bitWords] using hin,
        ?_, hvalid, hbounded, rfl⟩
      simpa [bitWords] using hremaining
  | cons b rest ih =>
      simp only [List.length_cons] at hcountB hlen
      have hcond :
          (Cond.lt (.var "graph.header.i")
            (.var "graph.header.len")).evalB B σ =
              some true := by
        have hiB : i < B := by omega
        have hlt : i < i + (b :: rest).length := by
          simp only [List.length_cons]
          omega
        simpa [hi, hlen, hlt] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ)
              (x := "graph.header.i")
              (by simpa [hi] using hiB))
            (evalB_var (B := B) (σ := σ)
              (x := "graph.header.len")
              (by simpa [hlen] using hcountB)))
      let next := binaryScanStep st b
      have hnextFit :
          next.value + next.place < B := by
        simpa [AllHeaderPrefixesFit, next] using
          htrackFit [b] rest (by simp)
      have hplace : 2 * st.place < B := by
        simpa [next, binaryScanStep] using
          (lt_of_le_of_lt
            (Nat.le_add_left _ _) hnextFit)
      have hvalue :
          st.value + bitWord b * st.place < B := by
        have hle : next.value < B := by omega
        cases b <;>
          simpa [next, binaryScanStep, bitWord]
            using hle
      have hword :
          σ.inp = bitWord b ::
            (bitWords rest ++ tail) := by
        simpa [bitWords] using hin
      have hphysical :
          (bitWord b :: (bitWords rest ++ tail)).length < B := by
        simpa [bitWords] using hinputB
      have hrem :
          σ.vars "input.remaining" =
            (bitWord b ::
              (bitWords rest ++ tail)).length := by
        simpa [bitWords] using hremaining
      obtain ⟨υ, hrBit, htrackυ, hiυ,
        hinυ, hremainingυ, hvalidυ,
        hboundedυ, houtυ⟩ :=
        readSafeBinaryHeaderBit_canonical
          B i st b (bitWords rest ++ tail) σ
          hB hphysical (by omega)
          hplace hvalue hi htrack hword
          hrem hvalid hbounded
      have hlenυ :
          υ.vars "graph.header.len" =
            (i + 1) + rest.length := by
        rw [hrBit.frame_var "graph.header.len"
          (by decide)]
        omega
      have hcountυ :
          (i + 1) + rest.length < B := by
        omega
      have hinputυ :
          (bitWords rest ++ tail).length < B := by
        simp [bitWords] at hinputB ⊢
        omega
      obtain ⟨τ, hrRest, hiτ, hlenτ,
        htrackτ, hinτ, hremainingτ,
        hvalidτ, hboundedτ, houtτ⟩ :=
        ih (i + 1) next υ hcountυ
          hinputυ
          (allHeaderPrefixesFit_tail B st b rest
            htrackFit)
          hiυ hlenυ htrackυ hinυ
          hremainingυ hvalidυ hboundedυ
      obtain ⟨kb, hkb, hbsBit⟩ := hrBit
      obtain ⟨kr, hkr, hbsRest⟩ := hrRest
      have hrWhole : Run B
          readSafeBinaryHeaderLoop σ τ
          (44 * (b :: rest).length + 4) := by
        unfold readSafeBinaryHeaderLoop at hbsRest ⊢
        exact ⟨4 + kb + kr, by
          simp only [List.length_cons]
          omega,
          .while_true hcond hbsBit hbsRest⟩
      refine ⟨τ, hrWhole, ?_, ?_, ?_,
        hinτ, hremainingτ, hvalidτ,
        hboundedτ, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega
      · simpa [List.foldl_cons, next]
          using htrackτ
      · exact houtτ.trans houtυ

end CircuitSafeBinaryLoopRAM
end FairDivision.FE.Hardness
