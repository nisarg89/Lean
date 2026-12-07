import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphNeighborMarkRAM
import Mathlib.Tactic

/-!
# One full neighbor-selector row step

The target marker runs before the already costed outdegree step.  The
row prefix count and cursor advance together, while the selected target
remains stored after its unique hit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace NeighborSelectProgram

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open OutDegreeStepRAM

theorem selectedNeighborStep_run {n : ℕ}
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (u : Fin n) (r : Fin (G.outNeighbors u).card)
    (B : ℕ) (hB : 3 < B)
    (hNB : n * n + n + 1 < B)
    (σ : Env)
    (hI : SelectInvariant G u r σ)
    (hi : σ.vars "graph.j" < n) :
    ∃ τ, Run B selectedNeighborStep σ τ 53 ∧
      SelectInvariant G u r τ ∧
      τ.vars "graph.j" = σ.vars "graph.j" + 1 ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  rcases hI with ⟨hedges, hn, hu, hrank,
    hacc, hjle, htarget⟩
  let i := σ.vars "graph.j"
  obtain ⟨υ, hrMark, htargetMark,
    haccυ, hjυ, hnυ, huυ,
    hrankυ, hedgesυ, hinυ, houtυ⟩ :=
    markSelectedNeighbor_run G u r i hi B hB hNB
      σ hedges hn hu rfl hacc hrank
  obtain ⟨τ, hrDegree, haccτ, hjτ,
    hnτ, huτ, hedgesτ, houtτ⟩ :=
    outDegreeStep_run G B hB
      (by omega) u (hG.2.2 u).2
      i hi υ hedgesυ hnυ huυ hjυ
      (by simpa [haccυ, i] using hacc)
  have hrankτ : τ.vars "descriptor.rank" =
      r.val := by
    rw [hrDegree.frame_var "descriptor.rank" (by decide)]
    exact hrankυ
  have htargetτ :
      (selectedOutgoingNeighbor G u r).val <
          τ.vars "graph.j" →
        τ.vars "descriptor.target" =
          (selectedOutgoingNeighbor G u r).val := by
    intro hselected
    have hselectedLe :
        (selectedOutgoingNeighbor G u r).val ≤ i := by
      rw [hjτ] at hselected
      omega
    rw [hrDegree.frame_var "descriptor.target" (by decide)]
    rw [htargetMark]
    by_cases heq : i =
        (selectedOutgoingNeighbor G u r).val
    · simp [heq]
    · have hbefore :
          (selectedOutgoingNeighbor G u r).val < i := by
        omega
      simp [heq, htarget hbefore]
  refine ⟨τ, ?_, ?_, by simpa [i] using hjτ,
    ?_, ?_⟩
  · simpa [selectedNeighborStep] using
      hrMark.seq hrDegree
  · refine ⟨hedgesτ, hnτ, huτ, hrankτ,
      ?_, ?_, htargetτ⟩
    · simpa [hjτ] using haccτ
    · omega
  · exact (hrDegree.frame_inp (by decide)).trans hinυ
  · exact houtτ.trans houtυ

end NeighborSelectProgram
end FairDivision.FE.Hardness
