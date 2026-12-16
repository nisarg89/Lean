import SantaClaus.Gap.AllocationLayout
import Algorithms.SC.WordOps

/-! Emit a canonical Santa Claus value table from a separated incidence
network. The input format is shared with the makespan reduction. -/
noncomputable section
namespace SantaClaus.AllocationLayout
open Complexity FairDivision.Optimization.UniformLaxProgramFP ScheduleLayout

def entry (w : Word) : Word :=
  value (pairFst (pairFst w)) (pairSnd (pairFst w)).length (pairSnd w).length

def row (w : Word) : Word :=
  emit (fun y => goods (pairFst y)) (fun y => frame (entry y)) w

def writer (z : Word) : Word :=
  pack [natBits (agents z), natBits (goods z), emit agents (fun y => frame (row y)) z]

set_option maxHeartbeats 1300000 in
-- uses: value_fp
theorem writer_fp : writer ∈ FP := by
  obtain ⟨ha, hg, hcell⟩ := value_fp
  have he : entry ∈ FP := hcell
    (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP)
    UnaryFn.index.lift UnaryFn.index
  have hr : row ∈ FP := emit_fp hg.lift (frame_fp he)
  have ht := emit_fp ha (frame_fp hr)
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP ha))
    (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP hg))
      (Cobham.appendFn_mem_FP (frame_fp ht) (constFn_mem_FP [])))) ?_
  intro z
  rfl

-- uses: size_exact value_exact emit_frames
theorem writer_exact (N : WideNet) (sep : N.separated) :
    writer (wideBits N) = encode N.instanceSC := by
  let I := N.instanceSC
  let z := wideBits N
  obtain ⟨ha, hg⟩ := size_exact N
  have hr (i : Fin I.n) :
      row (child z i) = tab (fun a => ratBits (I.v i a)) := by
    refine emit_frames (fun w => goods (pairFst w)) entry (child z i) _ ?_ ?_
    · simp only [child, pairFst_pair]
      exact hg
    · intro a
      simp only [entry, child, pairFst_pair, pairSnd_pair, List.length_replicate]
      exact value_exact N sep i a
  have ht := emit_frames agents row z (fun i => tab (fun a => ratBits (I.v i a))) ha hr
  unfold writer
  rw [ha, hg, ht]
  rfl

-- uses: writer_fp writer_exact runs_of_fp
theorem writer_runs :
    ∃ (M : Machine) (C d : ℕ), ∀ N : WideNet, N.separated → Runs M (wideBits N)
      (encode N.instanceSC) ((C:ℝ)*((wideBits N).length+1:ℝ)^d) := by
  obtain ⟨M, C, d, hM⟩ := runs_of_fp writer_fp
  refine ⟨M, C, d, ?_⟩
  intro N sep
  rw [← writer_exact N sep]
  exact hM _

end SantaClaus.AllocationLayout
