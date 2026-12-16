import SantaClaus.Applications.ScheduleLayout
import Algorithms.SC.WordOps

/-! A polynomial-time compiler from the unsplit incidence matrices to
the exact framed, two-time scheduling instance. -/
noncomputable section
namespace SantaClaus.ScheduleLayout
open Complexity FairDivision.Optimization.UniformLaxProgramFP

def entry (w : Word) : Word :=
  cell (pairFst (pairFst w)) (pairSnd (pairFst w)).length (pairSnd w).length

def row (w : Word) : Word :=
  emit (fun y => machines (pairFst y)) (fun y => frame (entry y)) w

def writer (z : Word) : Word :=
  pack [natBits (machines z), natBits (jobs z), emit jobs (fun y => frame (row y)) z]

set_option maxHeartbeats 1300000 in
-- uses: layout_fp
theorem writer_fp : writer ∈ FP := by
  obtain ⟨hm, hj, hcell⟩ := layout_fp
  have he : entry ∈ FP := hcell
    (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP)
    UnaryFn.index.lift UnaryFn.index
  have hr : row ∈ FP := emit_fp hm.lift (frame_fp he)
  have ht := emit_fp hj (frame_fp hr)
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP hm))
    (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP hj))
      (Cobham.appendFn_mem_FP (frame_fp ht) (constFn_mem_FP [])))) ?_
  intro z
  rfl

-- uses: dimensions cell_exact emit_frames
theorem writer_exact (N : WideNet) :
    writer (wideBits N) = schedBits N.splitNet.table := by
  let s := N.splitNet.table
  let z := wideBits N
  obtain ⟨hm, hj⟩ := dimensions N
  have hr (j : Fin s.jobs) :
      row (child z j) = tab (fun i => timed (s.duration j i)) := by
    refine emit_frames (fun w => machines (pairFst w)) entry (child z j) _ ?_ ?_
    · simp only [child, pairFst_pair]
      exact hm
    · intro i
      simp only [entry, child, pairFst_pair, pairSnd_pair, List.length_replicate]
      exact cell_exact N j i
  have ht := emit_frames jobs row z (fun j => tab (fun i => timed (s.duration j i))) hj hr
  unfold writer
  rw [hm, hj, ht]
  rfl

-- uses: writer_fp writer_exact runs_of_fp
theorem writer_runs :
    ∃ (M : Machine) (C d : ℕ), ∀ N : WideNet, Runs M (wideBits N)
      (schedBits N.splitNet.table) ((C:ℝ)*((wideBits N).length+1:ℝ)^d) := by
  obtain ⟨M, C, d, hM⟩ := runs_of_fp writer_fp
  refine ⟨M, C, d, ?_⟩
  intro N
  rw [← writer_exact]
  exact hM _

end SantaClaus.ScheduleLayout
