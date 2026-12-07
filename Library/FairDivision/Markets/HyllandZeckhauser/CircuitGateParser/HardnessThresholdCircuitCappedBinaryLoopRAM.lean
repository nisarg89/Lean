import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCappedBinaryStepRAM
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketBinaryGraphHeaderLoopRAM
import Mathlib.Tactic

/-!
# Counted capped binary scan on canonical fields

The cap is checked at each bit. The source theorem states the precise
prefix condition under which the fixed guarded loop follows the
ordinary low-endian scan. The physical validity and remaining-length
registers stay coherent throughout the loop. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitCappedBinaryLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitCappedBinaryStepRAM
open GraphBinaryHeaderLoopRAM
open HZBinaryTrackUpdateRAM LiteralBitEmitterRAM

/-- Every scan prefix leaves its binary place below the physical cap. -/
def AllHeaderPlacesBelowCap
    (cap : ℕ) (st : BinaryScanState)
    (bits : List Bool) : Prop :=
  ∀ pre suf, bits = pre ++ suf →
    (pre.foldl binaryScanStep st).place < cap

theorem allHeaderPlacesBelowCap_tail
    (cap : ℕ) (st : BinaryScanState)
    (b : Bool) (rest : List Bool)
    (h : AllHeaderPlacesBelowCap cap st
      (b :: rest)) :
    AllHeaderPlacesBelowCap cap
      (binaryScanStep st b) rest := by
  intro pre suf hsplit
  have hwhole :
      b :: rest = (b :: pre) ++ suf := by
    simpa [hsplit, List.append_assoc]
  have hplace := h (b :: pre) suf hwhole
  simpa [List.foldl_cons] using hplace

def readCappedBinaryHeaderLoop : Com :=
  .while (.lt (.var "graph.header.i")
    (.var "graph.header.len"))
    readCappedBinaryHeaderBit

/-- On every canonical body satisfying the cap condition, the fixed
counted scanner computes the exact binary track. -/
theorem readCappedBinaryHeaderLoop_canonical
    (B i cap : ℕ) (st : BinaryScanState)
    (bits : List Bool) (tail : List ℕ)
    (σ : Env)
    (hB : 2 < B)
    (hcapB : cap < B)
    (hcountB : i + bits.length < B)
    (hinputB :
      (bitWords bits ++ tail).length < B)
    (htrackFit : AllHeaderPrefixesFit B st bits)
    (hcapFit :
      AllHeaderPlacesBelowCap cap st bits)
    (hi : σ.vars "graph.header.i" = i)
    (hlen :
      σ.vars "graph.header.len" =
        i + bits.length)
    (hcap : σ.vars "input.cap" = cap)
    (htrack :
      RepresentsTrack "graph.header" st σ)
    (hin : σ.inp = bitWords bits ++ tail)
    (hremaining :
      σ.vars "input.remaining" =
        (bitWords bits ++ tail).length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B readCappedBinaryHeaderLoop
        σ τ (64 * bits.length + 4) ∧
      τ.vars "graph.header.i" =
        i + bits.length ∧
      τ.vars "graph.header.len" =
        i + bits.length ∧
      τ.vars "input.cap" = cap ∧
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
      have hrStop : Run B
          readCappedBinaryHeaderLoop σ σ 4 := by
        simpa [readCappedBinaryHeaderLoop,
          Cond.size, Expr.size] using
          (Run.while_false
            (c := readCappedBinaryHeaderBit)
            hcond)
      refine ⟨σ, by simpa using hrStop,
        by simpa using hi,
        by simpa using hlen, hcap,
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
        have hlt :
            i < i + (b :: rest).length := by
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
      have hplaceCap : st.place < cap := by
        simpa [AllHeaderPlacesBelowCap] using
          hcapFit [] (b :: rest) (by simp)
      have hword :
          σ.inp = bitWord b ::
            (bitWords rest ++ tail) := by
        simpa [bitWords] using hin
      have hphysical :
          (bitWord b ::
            (bitWords rest ++ tail)).length < B := by
        simpa [bitWords] using hinputB
      have hrem :
          σ.vars "input.remaining" =
            (bitWord b ::
              (bitWords rest ++ tail)).length := by
        simpa [bitWords] using hremaining
      obtain ⟨υ, hrBit, htrackυ, hiυ,
        hcapυ, hinυ, hremainingυ,
        hvalidυ, hboundedυ, houtυ⟩ :=
        readCappedBinaryHeaderBit_canonical
          B i cap st b
          (bitWords rest ++ tail) σ
          hB hphysical (by omega)
          hplace hvalue hcapB hplaceCap
          hi hcap htrack hword hrem
          hvalid hbounded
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
        hcapτ, htrackτ, hinτ,
        hremainingτ, hvalidτ,
        hboundedτ, houtτ⟩ :=
        ih (i + 1) next υ hcountυ
          hinputυ
          (allHeaderPrefixesFit_tail B st b rest
            htrackFit)
          (allHeaderPlacesBelowCap_tail
            cap st b rest hcapFit)
          hiυ hlenυ hcapυ htrackυ
          hinυ hremainingυ hvalidυ
          hboundedυ
      obtain ⟨kb, hkb, hbsBit⟩ := hrBit
      obtain ⟨kr, hkr, hbsRest⟩ := hrRest
      have hrWhole : Run B
          readCappedBinaryHeaderLoop σ τ
          (64 * (b :: rest).length + 4) := by
        unfold readCappedBinaryHeaderLoop
          at hbsRest ⊢
        exact ⟨4 + kb + kr, by
          simp only [List.length_cons]
          omega,
          .while_true hcond hbsBit hbsRest⟩
      refine ⟨τ, hrWhole, ?_, ?_,
        hcapτ, ?_, hinτ, hremainingτ,
        hvalidτ, hboundedτ, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega
      · simpa [List.foldl_cons, next]
          using htrackτ
      · exact houtτ.trans houtυ

end CircuitCappedBinaryLoopRAM
end FairDivision.FE.Hardness
