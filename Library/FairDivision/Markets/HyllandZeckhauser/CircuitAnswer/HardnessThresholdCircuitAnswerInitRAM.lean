import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerWordBound
import Lax808846Proofs.Lib.Fill
import Lax109476Proofs.RamInput

/-!
# Physical initialization of the circuit-answer coordinate parser

The IMP+ initial environment has zeroed arrays. A canonical rational
zero has denominator one, so the threshold-coordinate denominator array
must be filled before the guarded entry reader runs. The physical input
tape begins with its Boolean-word length. This module fills the array
and consumes that header, reusing the generic verified fill and input
routines.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerInitRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Reasoning.Lib
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM

/-- Fill the coordinate denominator array with ones, then consume the
length-prefixed threshold-answer input and set safe-read counters. -/
def initializeCoordinatesAndInput (N : ℕ) : Com :=
  .seq (.assign "circuit.coord.count" (.lit N))
    (.seq
      (.seq (.assign "circuit.coord.init.i" (.lit 0))
        (.while
          (.lt (.var "circuit.coord.init.i")
            (.var "circuit.coord.count"))
          (Fill.put "circuit.coord.d"
            "circuit.coord.init.i" (.lit 1))))
      startInput)

/-- Exact preparation of the canonical zero rational array and physical
answer tape. -/
theorem initializeCoordinatesAndInput_spec
    (B N : ℕ) (bits : List Bool)
    (hB : 1 < B) (hN : N < B) :
    Spec B
      (fun σ =>
        σ.arrs "circuit.coord.s" = List.replicate N 0 ∧
        σ.arrs "circuit.coord.n" = List.replicate N 0 ∧
        σ.arrs "circuit.coord.d" = List.replicate N 0 ∧
        σ.inp = bits.length :: bitWords bits ∧
        σ.InpBounded B)
      (initializeCoordinatesAndInput N)
      (fun σ τ =>
        Represents "circuit.coord"
          (List.replicate N 0) τ ∧
        τ.vars "circuit.coord.count" = N ∧
        τ.inp = bitWords bits ∧
        τ.vars "input.remaining" =
          (bitWords bits).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (11 * N + 11) := by
  intro σ ⟨hs, hn, hd, hinp, hbounded⟩
  let υ := σ.setVar "circuit.coord.count" N
  have hset : Run B
      (.assign "circuit.coord.count" (.lit N))
      σ υ 2 := by
    simpa [υ] using
      (Run.assign (evalB_lit (B := B) (σ := σ) hN))
  have hcount : υ.vars "circuit.coord.count" = N := by
    simp [υ, Env.setVar]
  have hdυ : υ.arrs "circuit.coord.d" =
      List.replicate N 0 := by
    simpa [υ] using hd
  have hfillSpec :=
    Fill.loop_spec B N "circuit.coord.d"
      "circuit.coord.init.i" "circuit.coord.count"
      (.lit 1) (fun _ => 1)
      (by decide) hN
      (by
        intro ρ _ _ _
        exact evalB_lit (B := B) (σ := ρ) hB)
  obtain ⟨θ, hfill, hfilled, _⟩ :=
    hfillSpec υ
      ⟨⟨fun _ => 0,
        by simpa [replicate_eq_arrOf] using hdυ⟩,
        hcount⟩
  obtain ⟨g, harray, hg⟩ := hfilled
  have hdθ : θ.arrs "circuit.coord.d" =
      List.replicate N 1 := by
    calc
      θ.arrs "circuit.coord.d" = arrOf N g := harray
      _ = arrOf N (fun _ => 1) :=
        arrOf_congr (fun i hi => hg i hi)
      _ = List.replicate N 1 :=
        (replicate_eq_arrOf N 1).symm
  have hsθ : θ.arrs "circuit.coord.s" =
      List.replicate N 0 := by
    rw [hfill.frame_arr "circuit.coord.s" (by decide)]
    simpa [υ] using hs
  have hnθ : θ.arrs "circuit.coord.n" =
      List.replicate N 0 := by
    rw [hfill.frame_arr "circuit.coord.n" (by decide)]
    simpa [υ] using hn
  have hcountθ : θ.vars "circuit.coord.count" = N := by
    rw [hfill.frame_var "circuit.coord.count" (by decide)]
    exact hcount
  have hinpθ : θ.inp =
      bits.length :: bitWords bits := by
    rw [hfill.frame_inp (by decide)]
    simpa [υ] using hinp
  have hboundedθ : θ.InpBounded B :=
    hfill.inpBounded (hset.inpBounded hbounded)
  have hlen : bits.length = (bitWords bits).length := by
    simp [bitWords]
  obtain ⟨τ, hstart, hinpτ, hremainingτ,
    hvalidτ, hboundedτ, _⟩ :=
    startInput_spec B (bitWords bits) hB θ
      ⟨by simpa [hlen] using hinpθ, hboundedθ⟩
  have hsτ : τ.arrs "circuit.coord.s" =
      List.replicate N 0 := by
    rw [hstart.frame_arr "circuit.coord.s" (by decide)]
    exact hsθ
  have hnτ : τ.arrs "circuit.coord.n" =
      List.replicate N 0 := by
    rw [hstart.frame_arr "circuit.coord.n" (by decide)]
    exact hnθ
  have hdτ : τ.arrs "circuit.coord.d" =
      List.replicate N 1 := by
    rw [hstart.frame_arr "circuit.coord.d" (by decide)]
    exact hdθ
  have hcountτ : τ.vars "circuit.coord.count" = N := by
    rw [hstart.frame_var "circuit.coord.count" (by decide)]
    exact hcountθ
  have hrep : Represents "circuit.coord"
      (List.replicate N 0) τ := by
    simpa [Represents, rationalSign] using
      (show τ.arrs "circuit.coord.s" = List.replicate N 0 ∧
        τ.arrs "circuit.coord.n" = List.replicate N 0 ∧
        τ.arrs "circuit.coord.d" = List.replicate N 1 from
        ⟨hsτ, hnτ, hdτ⟩)
  have hout : τ.out = σ.out := by
    rw [hstart.out_eq (by decide),
      hfill.out_eq (by decide)]
    rfl
  refine ⟨τ, ?_, hrep, hcountτ, hinpτ,
    hremainingτ, hvalidτ, hboundedτ, hout⟩
  exact (hset.seq (hfill.seq hstart)).mono (by simp only [Expr.size]; omega)

end CircuitAnswerInitRAM
end FairDivision.FE.Hardness
