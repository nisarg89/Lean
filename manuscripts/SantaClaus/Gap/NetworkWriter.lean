import SantaClaus.Gap.IncidenceWriter
import SantaClaus.Gap.AllocationWriter
import SantaClaus.Applications.ScheduleWriter

/-! Convert the target list and the reduction threshold into the exact paired
output word for either allocation or scheduling. -/
noncomputable section
namespace SantaClaus.NetworkWriter
open Complexity IncidenceList

def pairedOutput (f : Word → Word) (z : Word) : Word :=
  pack [f (materialize (fieldAt z 0)), fieldAt z 1]

-- uses: materialize_fp
theorem pairedOutput_fp {f : Word → Word} (hf : f ∈ FP) : pairedOutput f ∈ FP := by
  have a := fieldAt_fp id_mem_FP (UnaryFn.const 0)
  have b := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  have g := mem_FP_comp (mem_FP_comp a materialize_fp) hf
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (frame_fp g)
    (Cobham.appendFn_mem_FP (frame_fp b) (constFn_mem_FP []))) ?_
  intro w
  rfl

-- uses: materialize_exact
theorem pairedOutput_exact {N : WideNet} (t : Targets N) (f : Word → Word) (a : Word) :
    pairedOutput f (pack [source t, a]) = pack [f (ScheduleLayout.wideBits N), a] := by
  unfold pairedOutput
  rw [fieldAt_pack _ _ (by simp), fieldAt_pack _ _ (by simp)]
  change pack [f (materialize (source t)), a] = _
  rw [materialize_exact]

-- uses: pairedOutput_fp pairedOutput_exact AllocationLayout.writer_fp AllocationLayout.writer_exact runs_of_fp
theorem allocation_runs :
    ∃ (M : Machine) (C d : ℕ), ∀ (N : WideNet) (t : Targets N) (A : ℕ), N.separated →
      Runs M (pack [source t, natBits A]) (pack [encode N.instanceSC, natBits A])
        ((C:ℝ)*((pack [source t, natBits A]).length+1:ℝ)^d) := by
  obtain ⟨M, C, d, hm⟩ := runs_of_fp (pairedOutput_fp AllocationLayout.writer_fp)
  refine ⟨M, C, d, ?_⟩
  intro N t A sep
  have h := hm (pack [source t, natBits A])
  rw [pairedOutput_exact, AllocationLayout.writer_exact N sep] at h
  exact h

-- uses: pairedOutput_fp pairedOutput_exact ScheduleLayout.writer_fp ScheduleLayout.writer_exact runs_of_fp
theorem schedule_runs :
    ∃ (M : Machine) (C d : ℕ), ∀ (N : WideNet) (t : Targets N) (A : ℕ),
      Runs M (pack [source t, natBits A])
        (pack [schedBits N.splitNet.table, natBits A])
        ((C:ℝ)*((pack [source t, natBits A]).length+1:ℝ)^d) := by
  obtain ⟨M, C, d, hm⟩ := runs_of_fp (pairedOutput_fp ScheduleLayout.writer_fp)
  refine ⟨M, C, d, ?_⟩
  intro N t A
  have h := hm (pack [source t, natBits A])
  rw [pairedOutput_exact, ScheduleLayout.writer_exact] at h
  exact h

end SantaClaus.NetworkWriter
