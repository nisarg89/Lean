import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCappedBinaryHeaderRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCappedBinaryTotalHeaderRAM
import Mathlib.Tactic

/-!
# Canonical branch of the total capped binary header

The same fixed total reader used on arbitrary Boolean words follows
the exact low-endian scan and finalizer on a canonical dimension within
the input-derived cap. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitCappedBinaryTotalCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphBinaryHeaderRAM GraphBinaryHeaderLoopRAM
open CircuitCappedBinaryLoopRAM
open CircuitCappedBinaryTotalHeaderRAM
open HZBinaryTrackUpdateRAM HZBinaryTrackFinishRAM
open LiteralBitEmitterRAM

/-- On a canonical binary body within the input-derived cap, the
physical reader returns the exact public natural number. -/
theorem readTotalCappedBinaryHeader_canonical
    (B n cap : ℕ) (tail : List ℕ)
    (hB : 2 ^ (Nat.size n + 1) < B)
    (hcapB : cap < B)
    (hcapFit :
      AllHeaderPlacesBelowCap cap
        ⟨0, 1, false, false⟩
        (Computability.encodeNat n))
    (hinputB :
      (bitWords (Computability.encodeNat n) ++
        tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.header.len" = Nat.size n ∧
        σ.vars "input.cap" = cap ∧
        σ.inp =
          bitWords (Computability.encodeNat n) ++
            tail ∧
        σ.vars "input.remaining" =
          (bitWords (Computability.encodeNat n) ++
            tail).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readTotalCappedBinaryHeader
      (fun σ τ =>
        τ.vars "graph.header.decoded" = n ∧
        τ.vars "graph.header.i" = Nat.size n ∧
        τ.vars "input.cap" = cap ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (64 * Nat.size n + 62) := by
  intro σ ⟨hlen, hcap, hin,
    hremaining, hvalid, hbounded⟩
  have htwo : 2 < B := by
    have hpow : 2 ^ 1 ≤
        2 ^ (Nat.size n + 1) :=
      Nat.pow_le_pow_right
        (by decide) (by omega)
    norm_num at hpow
    omega
  have hsizeB : Nat.size n < B := by
    have hself :
        Nat.size n < 2 ^ Nat.size n :=
      Nat.lt_two_pow_self
    have hpow : 2 ^ Nat.size n ≤
        2 ^ (Nat.size n + 1) :=
      Nat.pow_le_pow_right
        (by decide) (by omega)
    omega
  obtain ⟨υ, hrInit, hiυ, htrackυ,
    hlenυ, hinυ, houtυ⟩ :=
    initializeBinaryHeader_spec B
      (by omega) σ trivial
  have hcapυ :
      υ.vars "input.cap" = cap := by
    rw [hrInit.frame_var "input.cap"
      (by decide)]
    exact hcap
  have hremainingυ :
      υ.vars "input.remaining" =
        (bitWords
          (Computability.encodeNat n) ++
          tail).length := by
    rw [hrInit.frame_var "input.remaining"
      (by decide)]
    exact hremaining
  have hvalidυ :
      υ.vars "input.valid" = 1 := by
    rw [hrInit.frame_var "input.valid"
      (by decide)]
    exact hvalid
  have hboundedυ : υ.InpBounded B :=
    hrInit.inpBounded hbounded
  have hlenυ' :
      υ.vars "graph.header.len" =
        (0 : ℕ) +
          (Computability.encodeNat n).length := by
    rw [hlenυ, hlen]
    simp [encodeNat_length]
  have hfit : AllHeaderPrefixesFit B
      ⟨0, 1, false, false⟩
      (Computability.encodeNat n) :=
    encodedHeader_allPrefixesFit B n hB
  obtain ⟨θ, hrLoop, hiθ, hlenθ,
    hcapθ, htrackθ, hinθ,
    hremainingθ, hvalidθ,
    hboundedθ, houtθ⟩ :=
    readCappedBinaryHeaderLoop_canonical
      B 0 cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat n) tail υ
      htwo hcapB
      (by simpa [encodeNat_length] using
        hsizeB)
      hinputB hfit hcapFit
      hiυ hlenυ' hcapυ htrackυ
      (by simpa [hinυ] using hin)
      hremainingυ hvalidυ hboundedυ
  have hfinalFit :
      (binaryScanState
        (Computability.encodeNat n)).value +
      (binaryScanState
        (Computability.encodeNat n)).place < B := by
    simpa [binaryScanState] using
      hfit (Computability.encodeNat n) []
        (by simp)
  have htrackθ' :
      RepresentsTrack "graph.header"
        (binaryScanState
          (Computability.encodeNat n)) θ := by
    simpa [binaryScanState] using htrackθ
  obtain ⟨τ, hrFinish, hdecoded,
    _, hinτ, houtτ⟩ :=
    (finishTrack_spec B "graph.header"
      (binaryScanState
        (Computability.encodeNat n))
      (by omega) hfinalFit)
      θ htrackθ'
  simp only [String.reduceAppend] at hdecoded
  have hdecodedN :
      τ.vars "graph.header.decoded" = n := by
    rw [hdecoded,
      finishedTrackArithmetic_eq,
      finishBinaryScan_eq_decodeNaturalBits,
      decodeNaturalBits_eq,
      Computability.decode_encodeNat]
  have hiτ :
      τ.vars "graph.header.i" =
        Nat.size n := by
    rw [hrFinish.frame_var
      "graph.header.i" (by decide)]
    simpa [encodeNat_length] using hiθ
  have hcapτ :
      τ.vars "input.cap" = cap := by
    rw [hrFinish.frame_var
      "input.cap" (by decide)]
    exact hcapθ
  have hremainingτ :
      τ.vars "input.remaining" =
        tail.length := by
    rw [hrFinish.frame_var
      "input.remaining" (by decide)]
    exact hremainingθ
  have hvalidτ :
      τ.vars "input.valid" = 1 := by
    rw [hrFinish.frame_var
      "input.valid" (by decide)]
    exact hvalidθ
  have hcond :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B θ =
          some true := by
    simpa [hvalidθ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := θ)
          (x := "input.valid")
          (by simpa only [hvalidθ] using
            (show 1 < B by omega)))
        (evalB_lit (by omega : 1 < B)))
  have hrBranch : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (finishTrack "graph.header")
        .skip) θ τ 40 :=
    (Run.ite_true (d := (.skip : Com))
      hcond hrFinish).mono (by norm_num [Cond.size, Expr.size])
  refine ⟨τ, ?_, hdecodedN, hiτ,
    hcapτ, ?_, hremainingτ, hvalidτ,
    hrFinish.inpBounded hboundedθ, ?_⟩
  · simpa [readTotalCappedBinaryHeader,
      Nat.add_assoc] using
        (hrInit.seq (hrLoop.seq hrBranch)).mono
          (by omega)
  · exact hinτ.trans hinθ
  · rw [houtτ, houtθ, houtυ]

end CircuitCappedBinaryTotalCanonicalRAM
end FairDivision.FE.Hardness
