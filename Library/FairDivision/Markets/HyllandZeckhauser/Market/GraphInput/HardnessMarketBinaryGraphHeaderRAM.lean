import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketBinaryGraphHeaderLoopRAM
import Mathlib.Tactic

/-!
# Complete costed binary graph-dimension body

This fixed program resets one binary track, scans the exactly framed
Mathlib natural code, and finalizes its decoded value. The unary prefix
provides the bit count.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphBinaryHeaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphBinaryHeaderLoopRAM
open HZBinaryTrackUpdateRAM HZBinaryTrackFinishRAM
open LiteralBitEmitterRAM

def initializeBinaryHeader : Com :=
  .seq (.assign "graph.header.i" (.lit 0))
    (.seq (.assign "graph.header.value" (.lit 0))
      (.seq (.assign "graph.header.place" (.lit 1))
        (.seq (.assign "graph.header.lastZero" (.lit 0))
          (.assign "graph.header.seen" (.lit 0)))))

theorem initializeBinaryHeader_spec
    (B : ℕ) (hB : 1 < B) :
    Spec B (fun _ => True)
      initializeBinaryHeader
      (fun σ τ =>
        τ.vars "graph.header.i" = 0 ∧
        RepresentsTrack "graph.header"
          ⟨0, 1, false, false⟩ τ ∧
        τ.vars "graph.header.len" =
          σ.vars "graph.header.len" ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      10 := by
  intro σ _
  run_vcg
  all_goals simp_all [initializeBinaryHeader,
    RepresentsTrack, Env.setVar, bitWord]

def readBinaryHeader : Com :=
  .seq initializeBinaryHeader
    (.seq readBinaryHeaderLoop
      (finishTrack "graph.header"))

theorem readBinaryHeader_spec
    (B n : ℕ) (tail : List ℕ)
    (hB : 2 ^ (Nat.size n + 1) < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.header.len" = Nat.size n ∧
        σ.inp = bitWords (Computability.encodeNat n) ++ tail)
      readBinaryHeader
      (fun σ τ =>
        τ.vars "graph.header.decoded" = n ∧
        τ.vars "graph.header.i" = Nat.size n ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (25 * Nat.size n + 22) := by
  intro σ ⟨hlen, hin⟩
  have htwo : 2 < B := by
    have hpow : 2 ^ 1 ≤ 2 ^ (Nat.size n + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow
    omega
  have hsizeB : Nat.size n < B := by
    have hself : Nat.size n < 2 ^ Nat.size n :=
      Nat.lt_two_pow_self
    have hpow : 2 ^ Nat.size n ≤
        2 ^ (Nat.size n + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨υ, hrInit, hiυ, htrackυ,
    hlenυ, hinυ, houtυ⟩ :=
    initializeBinaryHeader_spec B (by omega) σ trivial
  have hlenυ' : υ.vars "graph.header.len" =
      (0 : ℕ) + (Computability.encodeNat n).length := by
    rw [hlenυ, hlen]
    simp [encodeNat_length]
  have hfit : AllHeaderPrefixesFit B
      ⟨0, 1, false, false⟩
      (Computability.encodeNat n) :=
    encodedHeader_allPrefixesFit B n hB
  obtain ⟨θ, hrLoop, hiθ, hlenθ,
    htrackθ, hinθ, houtθ⟩ :=
    readBinaryHeaderLoop_run B 0
      ⟨0, 1, false, false⟩
      (Computability.encodeNat n) tail υ htwo
      (by simpa [encodeNat_length] using hsizeB)
      hfit hiυ hlenυ'
      htrackυ (by simpa [hinυ] using hin)
  have hfinalFit :
      (binaryScanState (Computability.encodeNat n)).value +
        (binaryScanState (Computability.encodeNat n)).place < B := by
    simpa [binaryScanState] using
      hfit (Computability.encodeNat n) [] (by simp)
  have htrackθ' : RepresentsTrack "graph.header"
      (binaryScanState (Computability.encodeNat n)) θ := by
    simpa [binaryScanState] using htrackθ
  obtain ⟨τ, hrFinish, hdecoded,
      _, hinτ, houtτ⟩ :=
    (finishTrack_spec B "graph.header"
      (binaryScanState (Computability.encodeNat n))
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
  have hiτ : τ.vars "graph.header.i" = Nat.size n := by
    rw [hrFinish.frame_var "graph.header.i" (by decide)]
    simpa [encodeNat_length] using hiθ
  refine ⟨τ, ?_, hdecodedN, hiτ, ?_, ?_⟩
  · apply Run.mono (hrInit.seq (hrLoop.seq hrFinish))
    rw [encodeNat_length]
    omega
  · exact hinτ.trans hinθ
  · rw [houtτ, houtθ, houtυ]

end GraphBinaryHeaderRAM
end FairDivision.FE.Hardness
