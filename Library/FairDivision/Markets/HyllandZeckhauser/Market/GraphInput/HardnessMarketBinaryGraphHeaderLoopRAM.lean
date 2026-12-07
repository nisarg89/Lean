import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketBinaryGraphHeaderStepRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBinaryTrackFinishRAM
import Mathlib.Tactic

/-!
# Counted binary body of the graph dimension

The loop consumes exactly the unary size's number of binary bits and
maintains Mathlib's low-endian natural decoder state. A prefix-fit
predicate states all intermediate word bounds.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphBinaryHeaderLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphBinaryHeaderStepRAM
open HZBinaryTrackUpdateRAM LiteralBitEmitterRAM

/-- One bound for every state reached by scanning a prefix. -/
def AllHeaderPrefixesFit
    (B : ℕ) (st : BinaryScanState) (bits : List Bool) : Prop :=
  ∀ «prefix» suffix : List Bool,
    bits = «prefix» ++ suffix →
      let next := «prefix».foldl binaryScanStep st
      next.value + next.place < B

lemma allHeaderPrefixesFit_head
    (B : ℕ) (st : BinaryScanState) (bits : List Bool)
    (hfit : AllHeaderPrefixesFit B st bits) :
    st.value + st.place < B := by
  simpa [AllHeaderPrefixesFit] using
    hfit [] bits (by simp)

lemma allHeaderPrefixesFit_tail
    (B : ℕ) (st : BinaryScanState) (b : Bool)
    (bits : List Bool)
    (hfit : AllHeaderPrefixesFit B st (b :: bits)) :
    AllHeaderPrefixesFit B (binaryScanStep st b) bits := by
  intro «prefix» suffix heq
  have hwhole : b :: bits = (b :: «prefix») ++ suffix := by
    simpa [heq]
  simpa [List.foldl_cons] using
    hfit (b :: «prefix») suffix hwhole

def readBinaryHeaderLoop : Com :=
  .while (.lt (.var "graph.header.i")
    (.var "graph.header.len")) readBinaryHeaderBit

theorem readBinaryHeaderLoop_run
    (B i : ℕ) (st : BinaryScanState)
    (bits : List Bool) (tail : List ℕ) (σ : Env)
    (hB : 2 < B)
    (hcountB : i + bits.length < B)
    (htrackFit : AllHeaderPrefixesFit B st bits)
    (hi : σ.vars "graph.header.i" = i)
    (hlen : σ.vars "graph.header.len" = i + bits.length)
    (htrack : RepresentsTrack "graph.header" st σ)
    (hin : σ.inp = bitWords bits ++ tail) :
    ∃ τ, Run B readBinaryHeaderLoop σ τ
      (25 * bits.length + 4) ∧
      τ.vars "graph.header.i" = i + bits.length ∧
      τ.vars "graph.header.len" = i + bits.length ∧
      RepresentsTrack "graph.header"
        (bits.foldl binaryScanStep st) τ ∧
      τ.inp = tail ∧ τ.out = σ.out := by
  induction bits generalizing i st σ with
  | nil =>
      have hiB : i < B := by simpa using hcountB
      have hcond :
          (Cond.lt (.var "graph.header.i")
            (.var "graph.header.len")).evalB B σ =
              some false := by
        simpa [hi, hlen] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ) (x := "graph.header.i")
              (by simpa only [hi] using hiB))
            (evalB_var (B := B) (σ := σ) (x := "graph.header.len")
              (by simpa only [hlen] using hcountB)))
      have hrStop : Run B readBinaryHeaderLoop σ σ 4 := by
        simpa [readBinaryHeaderLoop, Cond.size, Expr.size]
          using (Run.while_false (c := readBinaryHeaderBit) hcond)
      exact ⟨σ, by simpa using hrStop,
        by simpa using hi, by simpa using hlen,
        by simpa using htrack,
        by simpa [bitWords] using hin, rfl⟩
  | cons b rest ih =>
      have hcount : i + (b :: rest).length < B := hcountB
      have hlength : i + (b :: rest).length = (i + 1) + rest.length := by
        simp only [List.length_cons]
        omega
      have hcountNext : (i + 1) + rest.length < B := by
        simpa only [hlength] using hcount
      have hiNextB : i + 1 < B := by omega
      have hcond :
          (Cond.lt (.var "graph.header.i")
            (.var "graph.header.len")).evalB B σ =
              some true := by
        have hiB : i < B := by omega
        have hlenB : i + (b :: rest).length < B := hcount
        have hlt : i < i + (b :: rest).length := by rw [hlength]; omega
        simpa [hi, hlen, hlt] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ) (x := "graph.header.i")
              (by simpa only [hi] using hiB))
            (evalB_var (B := B) (σ := σ) (x := "graph.header.len")
              (by simpa only [hlen] using hlenB)))
      let next := binaryScanStep st b
      have hnextFit : next.value + next.place < B := by
        simpa [AllHeaderPrefixesFit, next] using
          htrackFit [b] rest (by simp)
      have hplace : 2 * st.place < B := by
        simpa [next, binaryScanStep] using
          (lt_of_le_of_lt (Nat.le_add_left _ _) hnextFit)
      have hvalue :
          st.value + bitWord b * st.place < B := by
        have hle : next.value < B := by omega
        cases b <;> simpa [next, binaryScanStep, bitWord] using hle
      have hinput :
          σ.inp = bitWord b :: (bitWords rest ++ tail) := by
        simpa [bitWords] using hin
      obtain ⟨υ, hrBit, htrackυ, hiυ,
        hinυ, houtυ⟩ :=
        readBinaryHeaderBit_run B i st b
          (bitWords rest ++ tail) σ
          hB hiNextB hplace hvalue
          hi htrack hinput
      have hlenυ : υ.vars "graph.header.len" =
          (i + 1) + rest.length := by
        rw [hrBit.frame_var "graph.header.len" (by decide)]
        simpa only [hlength] using hlen
      have hcountυ : (i + 1) + rest.length < B := by
        simpa only [hlength] using hcount
      obtain ⟨τ, hrRest, hiτ, hlenτ,
        htrackτ, hinτ, houtτ⟩ :=
        ih (i + 1) next υ hcountυ
          (allHeaderPrefixesFit_tail B st b rest htrackFit)
          hiυ hlenυ htrackυ hinυ
      obtain ⟨kb, hkb, hbsBit⟩ := hrBit
      obtain ⟨kr, hkr, hbsRest⟩ := hrRest
      have hrWhole : Run B readBinaryHeaderLoop σ τ
          (25 * (b :: rest).length + 4) := by
        unfold readBinaryHeaderLoop
        exact ⟨4 + kb + kr, by
          simp only [List.length_cons]
          omega,
          .while_true hcond hbsBit hbsRest⟩
      refine ⟨τ, hrWhole, ?_, ?_, ?_, hinτ, ?_⟩
      · simpa only [hlength] using hiτ
      · simpa only [hlength] using hlenτ
      · simpa [List.foldl_cons, next] using htrackτ
      · exact houtτ.trans houtυ

/-- A complete canonical body has enough space when the machine word
bound exceeds twice the maximum binary place. -/
theorem encodedHeader_allPrefixesFit
    (B n : ℕ)
    (hB : 2 ^ (Nat.size n + 1) < B) :
    AllHeaderPrefixesFit B
      ⟨0, 1, false, false⟩ (Computability.encodeNat n) := by
  have hLittleBound (bits : List Bool) : littleEndianValue bits < 2 ^ bits.length := by
    induction bits with
    | nil => simp [littleEndianValue]
    | cons b rest ih =>
        cases b <;> simp [littleEndianValue, pow_succ] <;> omega
  intro «prefix» suffix heq
  have hlen : «prefix».length ≤ Nat.size n := by
    have hpre : «prefix».length ≤
        (Computability.encodeNat n).length := by
      rw [heq]
      simp
    simpa [encodeNat_length] using hpre
  have hplace :
      (binaryScanState «prefix»).place = 2 ^ «prefix».length :=
    (binaryScanState_invariant «prefix»).2.1
  have hvalue :
      (binaryScanState «prefix»).value <
        (binaryScanState «prefix»).place := by
    have hv := (binaryScanState_invariant «prefix»).1
    rw [hv, hplace]
    exact hLittleBound «prefix»
  have hpower : 2 ^ «prefix».length ≤ 2 ^ Nat.size n :=
    Nat.pow_le_pow_right (by decide) hlen
  have htwice : 2 * (2 ^ Nat.size n) < B := by
    simpa [pow_succ, Nat.mul_comm] using hB
  change (binaryScanState «prefix»).value +
    (binaryScanState «prefix»).place < B
  omega

end GraphBinaryHeaderLoopRAM
end FairDivision.FE.Hardness
