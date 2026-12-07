import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeBinaryLoopRAM
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketBinaryGraphHeaderRAM
import Mathlib.Tactic

/-!
# Complete safe binary body of a public circuit dimension

The fixed command initializes Mathlib's low-endian scanner, reads the
unary-declared number of numeric bits with guarded input operations,
and finalizes the decoded natural. It agrees with the existing public
codec on canonical bodies.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeBinaryHeaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphBinaryHeaderRAM GraphBinaryHeaderLoopRAM
open CircuitSafeBinaryLoopRAM
open HZBinaryTrackUpdateRAM HZBinaryTrackFinishRAM
open LiteralBitEmitterRAM

def readSafeBinaryHeader : Com :=
  .seq initializeBinaryHeader
    (.seq readSafeBinaryHeaderLoop
      (finishTrack "graph.header"))

theorem readSafeBinaryHeader_canonical
    (B n : ℕ) (tail : List ℕ)
    (hB : 2 ^ (Nat.size n + 1) < B)
    (hinputB :
      (bitWords (Computability.encodeNat n) ++
        tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.header.len" = Nat.size n ∧
        σ.inp =
          bitWords (Computability.encodeNat n) ++
            tail ∧
        σ.vars "input.remaining" =
          (bitWords (Computability.encodeNat n) ++
            tail).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeBinaryHeader
      (fun σ τ =>
        τ.vars "graph.header.decoded" = n ∧
        τ.vars "graph.header.i" = Nat.size n ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (44 * Nat.size n + 22) := by
  intro σ ⟨hlen, hin, hremaining,
    hvalid, hbounded⟩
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
    htrackθ, hinθ, hremainingθ,
    hvalidθ, hboundedθ, houtθ⟩ :=
    readSafeBinaryHeaderLoop_canonical
      B 0 ⟨0, 1, false, false⟩
      (Computability.encodeNat n) tail υ
      htwo
      (by simpa [encodeNat_length] using
        hsizeB)
      hinputB
      hfit hiυ hlenυ' htrackυ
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
  have hdecodedN :
      τ.vars "graph.header.decoded" = n := by
    change τ.vars ("graph.header" ++ ".decoded") = n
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
  refine ⟨τ, ?_, hdecodedN, hiτ,
    ?_, hremainingτ, hvalidτ,
    hrFinish.inpBounded hboundedθ, ?_⟩
  · apply Run.mono (hrInit.seq (hrLoop.seq hrFinish))
    rw [encodeNat_length]
    omega
  · exact hinτ.trans hinθ
  · rw [houtτ, houtθ, houtυ]

end CircuitSafeBinaryHeaderRAM
end FairDivision.FE.Hardness
