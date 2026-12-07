import ArithmeticPrograms.RAM.FixedAgentCandidateFrameSliceRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-! Literal forward slices whose offsets are held in immutable registers. -/

set_option autoImplicit false

namespace FairDivision.FE.RegisteredSliceRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CandidateFrameSliceRAM

def program (source start count : String) : Com :=
  .seq (.assign "slice.start" (.var start))
  (.seq (.assign "slice.count" (.var count)) (writeSlice source))

theorem program_spec (B : ℕ) (source start count : String) (xs : List ℕ)
    (first size : ℕ) (hFirst : first < B) (hSize : size < B)
    (hEnd : first + size ≤ xs.length) (hEndB : first + size < B)
    (hWords : ∀ u ∈ xs, u < B)
    (hStart : start ≠ "slice.count") (hCount : count ≠ "slice.start") :
    Spec B (fun σ => σ.arrs source = xs ∧ σ.vars start = first ∧ σ.vars count = size)
      (program source start count)
      (fun σ τ => τ.out = σ.out ++ (xs.drop first).take size)
      (13 * size + 10) := by
  intro σ ⟨hArray, hStartσ, hCountσ⟩
  let η := σ.setVar "slice.start" first
  have hStartRun : Run B (.assign "slice.start" (.var start)) σ η 2 := by
    apply Run.assign
    simpa only [hStartσ] using
      evalB_var (B := B) (σ := σ) (x := start) (by simpa only [hStartσ] using hFirst)
  let ρ := η.setVar "slice.count" size
  have hCountRun : Run B (.assign "slice.count" (.var count)) η ρ 2 := by
    apply Run.assign
    simpa [η, hCount, hCountσ] using
      evalB_var (B := B) (σ := η) (x := count) (by simpa [η, hCount, hCountσ] using hSize)
  obtain ⟨τ, hSlice, hOut, _, _, _⟩ :=
    (writeSlice_spec B source xs first size hEnd hEndB hWords) ρ
      ⟨by simpa [ρ, η] using hArray, by simp [ρ, η], by simp [ρ]⟩
  have hTrace : Run B (program source start count) σ τ
      (2 + (2 + (13 * size + 6))) := by
    simpa only [program] using hStartRun.seq (hCountRun.seq hSlice)
  refine ⟨τ, hTrace.mono (by omega), ?_⟩
  simpa only [ρ, η, Env.setVar] using hOut

end FairDivision.FE.RegisteredSliceRAM
