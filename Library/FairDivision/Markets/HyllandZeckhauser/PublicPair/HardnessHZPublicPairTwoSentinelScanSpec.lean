import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairTwoSentinelScanRAM
import Mathlib.Tactic

/-!
# One complete fixed source or graph segment scan

This module attaches the initial count reset and first read to the
costed while-loop proof. The resulting theorem is reusable for both
Boolean segments of every actual public graph-product output, with
an arbitrary unread tail after the numeric 2 sentinel.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairTwoSentinelScanSpec

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open HZPublicPairTwoSentinelPhysicalProgram
open HZPublicPairTwoSentinelScanRAM

/-- The fixed scan consumes one complete Boolean segment and its
numeric sentinel, buffers the segment faithfully, and counts it. -/
theorem scanSegment_bitWords_spec
    (B : ℕ) (array count : String)
    (hname : count ≠ "segment.cell")
    (bits : List Bool) (tail : List ℕ)
    (σ : Env)
    (hB : (bitWords bits).length + 2 < B)
    (hcap : (bitWords bits).length ≤
      (σ.arrs array).length)
    (hin : σ.inp =
      bitWords bits ++ 2 :: tail) :
    ∃ τ, Run B (scanSegment array count)
        σ τ (12 * bits.length + 7) ∧
      τ.vars count = bits.length ∧
      τ.vars "segment.cell" = 2 ∧
      τ.inp = tail ∧
      (τ.arrs array).take bits.length =
        bitWords bits ∧
      τ.out = σ.out := by
  let W := bitWords bits
  let υ := σ.setVar count 0
  let first := (W ++ [2]).headD 2
  let suffix := (W ++ [2]).tail ++ tail
  let θ := { υ.setVar "segment.cell" first
    with inp := suffix }
  have hzero :
      (Expr.lit 0).evalB B σ = some 0 :=
    evalB_lit (by omega)
  have hassign : Run B
      (.assign count (.lit 0)) σ υ 2 := by
    simpa [υ, Expr.size] using
      Run.assign hzero
  have hfirstInput : υ.inp =
      first :: suffix := by
    rw [show υ.inp = σ.inp by
      simp [υ, Env.setVar], hin]
    have hSplit (segment : List ℕ) :
        segment ++ 2 :: tail = (segment ++ [2]).headD 2 :: ((segment ++ [2]).tail ++ tail) := by
      cases segment <;> simp [List.append_assoc]
    exact hSplit W
  have hread : Run B readSentinelCell υ θ 1 := by
    simpa [readSentinelCell, θ] using
      (Run.read (x := "segment.cell")
        hfirstInput)
  have hθcount : θ.vars count = 0 := by
    simp [θ, υ, Env.setVar, hname]
  have hθcell : θ.vars "segment.cell" = first := by
    simp [θ, υ, Env.setVar]
  have hθinp : θ.inp = suffix := rfl
  have hθarr : (θ.arrs array).take 0 =
      ([] : List ℕ) := by simp [θ, υ, Env.setVar]
  have hθcap : W.length ≤
      (θ.arrs array).length := by
    simpa [θ, υ, Env.setVar, W]
      using hcap
  have hbits : ∀ v ∈ W, v < 2 := by
    intro v hv
    obtain ⟨b, _, rfl⟩ :=
      List.mem_map.mp hv
    cases b <;> simp [bitWord]
  obtain ⟨τ, hloop, hcount,
      hcell, hinτ, harr, hout⟩ :=
    scan_loop_run B array count hname
      [] W tail θ
      (by simpa [W] using hB)
      hbits hθcount
      (by simpa [first] using hθcell)
      (by simpa [suffix] using hθinp)
      hθarr (by simpa only [List.length_nil, Nat.zero_add] using hθcap)
  refine ⟨τ, ?_, ?_, hcell,
    hinτ, ?_, ?_⟩
  · have hClock : 2 + (1 + (12 * W.length + 4)) = 12 * bits.length + 7 := by
      simp only [W, bitWords, List.length_map]
      omega
    rw [← hClock]
    exact hassign.seq (hread.seq hloop)
  · simpa [W, bitWords] using hcount
  · simpa [W, bitWords] using harr
  · rw [hout]
    simp [θ, υ, Env.setVar]

end HZPublicPairTwoSentinelScanSpec
end FairDivision.FE.Hardness
