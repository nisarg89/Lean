import Algorithms.Complexity.Kuhn.WordPrograms.KuhnWordFieldSlices
import Algorithms.Complexity.Kuhn.WordPrograms.KuhnBareCell

/-! Read one coordinate or permutation entry from the actual canonical cell received from END-OF-LINE. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnCellColumns
open CRNT.Analysis.SpernerN FairDivision.Optimization Complexity RationalWordOpsFP UniformLaxProgramFP
open KuhnWordFieldSlices SpernerKuhnFixedWidthBitsRAM
abbrev W := List Bool
def state {n q : ℕ} (x : W) (j : Fin n) (c : Cell (j.val+1) q) :=
  ctx (KuhnMeshFrame.pack x n q) (kuhnRecursiveStateToList (some ⟨j,c⟩)) (j.val+1)
def baseField := slice qbits base
def permField := slice dbits perm
theorem fields_fp : baseField∈FP ∧ permField∈FP := slices_fp
theorem fields_exact {n q : ℕ} (x : W) (j : Fin n) (c : Cell (j.val+1) q) :
    (∀ i : Fin (j.val+2),baseField (child (state x j c) i)=bits (c.base i) q.size) ∧
    (∀ i : Fin (j.val+1),permField (child (state x j c) i)=bits (c.perm i).val (j.val+1).size) := by
  unfold state
  rw [KuhnBareCell.word j c]
  exact slices_exact x j.val c.base (fun k=>(c.perm k).val) _
end FairDivision.FE.MixedManna.KuhnCellColumns
