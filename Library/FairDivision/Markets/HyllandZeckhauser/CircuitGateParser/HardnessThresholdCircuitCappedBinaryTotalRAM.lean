import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCappedBinaryOverflowRAM
import Mathlib.Tactic

/-!
# Total capped binary body on full Boolean words

For a full Boolean body, the fixed scan either decodes every bit or
reaches the input-length cap and marks the field invalid. Both paths
have a linear source-language time bound. This is the main all-value
branch needed after the header-length check. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitCappedBinaryTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitCappedBinaryStepRAM
open CircuitCappedBinaryLoopRAM
open CircuitCappedBinaryOverflowRAM
open HZBinaryTrackUpdateRAM LiteralBitEmitterRAM

/-- A low-endian step preserves that its value is below its next
place, independently of the bit. -/
theorem binaryScanStep_value_lt_place
    (st : BinaryScanState) (b : Bool)
    (h : st.value < st.place) :
    (binaryScanStep st b).value <
      (binaryScanStep st b).place := by
  cases b <;>
    simp [binaryScanStep] <;> omega

/-- Full Boolean bodies are decoded exactly while they fit the cap;
if they do not fit, the validity register is zero. -/
theorem readCappedBinaryHeaderLoop_boolean_total
    (B i cap : ℕ) (st : BinaryScanState)
    (bits : List Bool) (tail : List ℕ)
    (σ : Env)
    (hB : 2 < B)
    (hwidth : 4 * cap < B)
    (hcount : i + bits.length < B)
    (hinput :
      (bitWords bits ++ tail).length < B)
    (hstate : st.value < st.place)
    (hplaceB : st.place < B)
    (hplaceBound : st.place ≤ 2 * cap)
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
        σ τ (100 * bits.length + 4) ∧
      τ.vars "graph.header.i" =
        i + bits.length ∧
      τ.vars "graph.header.len" =
        i + bits.length ∧
      τ.vars "input.cap" = cap ∧
      ((τ.vars "input.valid" = 1 ∧
          RepresentsTrack "graph.header"
            (bits.foldl binaryScanStep st) τ ∧
          τ.inp = tail ∧
          τ.vars "input.remaining" = tail.length ∧
          (bits.foldl binaryScanStep st).place ≤
            2 * cap) ∨
        (τ.vars "input.valid" = 0 ∧
          τ.vars "input.remaining" =
            τ.inp.length ∧
          τ.inp.length ≤
            (bitWords bits ++ tail).length)) ∧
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
              (by simpa [hi] using hcount))
            (evalB_var (B := B) (σ := σ)
              (x := "graph.header.len")
              (by simpa [hlen] using
                hcount)))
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
        Or.inl ?_, hbounded, rfl⟩
      exact ⟨hvalid, by simpa using htrack,
        by simpa [bitWords] using hin,
        by simpa [bitWords] using hremaining,
        by simpa using hplaceBound⟩
  | cons b rest ih =>
      simp only [List.length_cons] at hcount hlen
      have hindex : i + 1 < B := by omega
      have hcountNext : (i + 1) + rest.length < B := by omega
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
              (by simpa [hlen] using
                hcount)))
      have hcapB : cap < B := by omega
      have hplaceVar :
          σ.vars "graph.header.place" =
            st.place := htrack.2.1
      by_cases hsmall : st.place < cap
      · have hplaceB :
            2 * st.place < B := by
          omega
        have hbit : bitWord b ≤ 1 := by
          cases b <;> decide
        have hvalueB :
            st.value +
              bitWord b * st.place < B := by
          have hmul :
              bitWord b * st.place ≤
                st.place := by
            rcases b with _ | _ <;>
              simp [bitWord]
          omega
        have hword :
            σ.inp = bitWord b ::
              (bitWords rest ++ tail) := by
          simpa [bitWords] using hin
        have hphysical :
            (bitWord b ::
              (bitWords rest ++ tail)).length < B := by
          simpa [bitWords] using hinput
        have hrem :
            σ.vars "input.remaining" =
              (bitWord b ::
                (bitWords rest ++ tail)).length := by
          simpa [bitWords] using
            hremaining
        obtain ⟨υ, hrStep, htrackυ, hiυ,
          hcapυ, hinυ, hremainingυ,
          hvalidυ, hboundedυ,
          houtυ⟩ :=
          readCappedBinaryHeaderBit_canonical
            B i cap st b
            (bitWords rest ++ tail) σ
            hB hphysical hindex
            hplaceB hvalueB hcapB hsmall
            hi hcap htrack hword hrem
            hvalid hbounded
        have hlenυ :
            υ.vars "graph.header.len" =
              (i + 1) + rest.length := by
          rw [hrStep.frame_var
            "graph.header.len" (by decide)]
          omega
        have hcountυ :
            (i + 1) + rest.length < B := by
          exact hcountNext
        have hinputυ :
            (bitWords rest ++ tail).length < B := by
          simp [bitWords] at hinput ⊢
          omega
        obtain ⟨τ, hrRest, hiτ, hlenτ,
          hcapτ, hresultτ, hboundedτ,
          houtτ⟩ :=
          ih (i + 1)
            (binaryScanStep st b) υ
            hcountυ hinputυ
            (binaryScanStep_value_lt_place
              st b hstate)
            (by simpa [binaryScanStep] using
              hplaceB)
            (by simp [binaryScanStep]; omega)
            hiυ hlenυ hcapυ htrackυ
            hinυ hremainingυ hvalidυ
            hboundedυ
        obtain ⟨kb, hkb, hbsStep⟩ := hrStep
        obtain ⟨kr, hkr, hbsRest⟩ := hrRest
        have hrWhole : Run B
            readCappedBinaryHeaderLoop σ τ
            (100 * (b :: rest).length + 4) := by
          unfold readCappedBinaryHeaderLoop
            at hbsRest ⊢
          exact ⟨4 + kb + kr, by
            simp only [List.length_cons]
            omega,
            .while_true hcond hbsStep
              hbsRest⟩
        refine ⟨τ, hrWhole, ?_, ?_,
          hcapτ, ?_, hboundedτ, ?_⟩
        · simp only [List.length_cons]
          omega
        · simp only [List.length_cons]
          omega
        · rcases hresultτ with hgood | hbad
          · rcases hgood with
              ⟨hv, ht, hinTail, hremTail,
                hplaceTail⟩
            exact Or.inl
              ⟨hv, by simpa [List.foldl_cons]
                using ht, hinTail, hremTail,
                by simpa [List.foldl_cons]
                  using hplaceTail⟩
          · rcases hbad with
              ⟨hv, hremTail, hlenTail⟩
            exact Or.inr
              ⟨hv, hremTail, by
                simp only [bitWords,
                  List.map_cons,
                  List.length_append,
                  List.length_cons] at *
                omega⟩
        · exact houtτ.trans houtυ
      · have hover : cap ≤ st.place := by
          omega
        obtain ⟨υ, hrStep, hiυ, hcapυ,
          hplaceυ, hvalidυ, hinυ,
          hremainingυ, hboundedυ,
          houtυ⟩ :=
          readCappedBinaryHeaderBit_over_cap
            B i cap st.place σ hB
            hindex hcapB hplaceB
            hover hi hcap hplaceVar hbounded
        have hlenυ :
            υ.vars "graph.header.len" =
              (i + 1) + rest.length := by
          rw [hrStep.frame_var
            "graph.header.len" (by decide)]
          omega
        have hword :
            σ.inp = bitWords (b :: rest) ++
              tail := hin
        have hremainingυ' :
            υ.vars "input.remaining" =
              (bitWords (b :: rest) ++
                tail).length := by
          exact hremainingυ.trans hremaining
        obtain ⟨τ, hrRest, hiτ, hlenτ,
          hcapτ, _, hvalidτ, hinτ,
          hremainingτ, hboundedτ,
          houtτ⟩ :=
          readCappedBinaryHeaderLoop_invalid_over_cap
            B (i + 1) rest.length cap
            st.place
            (bitWords (b :: rest) ++ tail)
            υ hB hcountNext hcapB
            hplaceB hover hiυ hlenυ
            hcapυ hplaceυ hvalidυ
            (hinυ.trans hword)
            hremainingυ' hboundedυ
        obtain ⟨kb, hkb, hbsStep⟩ := hrStep
        obtain ⟨kr, hkr, hbsRest⟩ := hrRest
        have hrWhole : Run B
            readCappedBinaryHeaderLoop σ τ
            (100 * (b :: rest).length + 4) := by
          unfold readCappedBinaryHeaderLoop
            at hbsRest ⊢
          exact ⟨4 + kb + kr, by
            simp only [List.length_cons]
            omega,
            .while_true hcond hbsStep
              hbsRest⟩
        refine ⟨τ, hrWhole, ?_, ?_,
          hcapτ, Or.inr ?_, hboundedτ,
          ?_⟩
        · simp only [List.length_cons]
          omega
        · simp only [List.length_cons]
          omega
        · exact ⟨hvalidτ,
            by simpa [hinτ] using
              hremainingτ,
            by simp [hinτ]⟩
        · exact houtτ.trans houtυ

end CircuitCappedBinaryTotalRAM
end FairDivision.FE.Hardness
