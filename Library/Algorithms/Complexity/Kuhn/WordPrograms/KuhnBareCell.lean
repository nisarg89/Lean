import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnCanonicalListFields
import Algorithms.Complexity.Kuhn.WordPrograms.KuhnMeshFrame
/-! Actual public circuit labels of the canonical nested-state cell contain the unaltered base and permutation arrays. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnBareCell
open CRNT.Analysis.SpernerN SpernerKuhnFixedWidthBitsRAM SpernerKuhnFieldArrayReadRAM
open SpernerKuhnCellFieldReadRAM SpernerKuhnNestedCellPayloadRAM
theorem word {n q : ℕ} (j : Fin n) (c : Cell (j.val+1) q) :
    kuhnRecursiveStateToList (some ⟨j,c⟩)=false::(bits j.val n.size++ fields q.size (List.ofFn c.base)++
      fields (j.val+1).size (List.ofFn (fun k=>(c.perm k).val))++List.replicate (paddingLength n q (j.val+1)) false) := by
  rw [SpernerKuhnNestedWordListLayout.cell_toList,fields_word]
  simp only [baseValues,permValues,kuhnCellFields,BitVec.toNat_ofNatLT,List.append_assoc]
end FairDivision.FE.MixedManna.KuhnBareCell
