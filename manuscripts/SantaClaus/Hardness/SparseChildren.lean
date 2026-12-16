import SantaClaus.Hardness.SparseNormalize
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointSparsifyProgram

/-! Exact framed encodings of the disjoint pair of children. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

variable {F S : Word → Formula} {H : Word → Clause}

-- uses: member_fp Wire.filter Wire.map
theorem petals_fp (hS : Wire formula S) (hH : Wire clause H) :
    Wire formula (fun z => ExecPetalChildProgram.petals (S z) (H z)) := by
  have him := member_fp (read_wire raw pairSnd_mem_FP) hH.lift.lift
  have ht := (read_wire clause pairSnd_mem_FP).filter
    (fun t x => !decide (x ∈ H (pairFst t))) (him.not.of_iff fun _ => by simp)
  refine hS.map (fun z a => ExecPetalProgram.result a (H z)) ?_
  apply mem_FP_of_eq ht
  intro t
  apply congrArg clause.put
  refine List.filter_congr fun x _ => ?_
  simp

-- uses: opposite_fp Wire.map Wire.reverse
theorem negative_units_fp (hH : Wire clause H) :
    Wire formula (fun z => DisjointBranchProgram.negatedUnits opposite (H z)) := by
  exact hH.reverse.map (fun _ a => [opposite a])
    (opposite_fp (read_wire raw pairSnd_mem_FP)).singleton

-- uses: petals_fp negative_units_fp erase_fp absorb_fp
theorem children_fp (hF : Wire formula F) (hS : Wire formula S) (hH : Wire clause H) :
    Wire (many formula) (fun z => [ExecCoreChildProgram.result (F z) (S z) (H z),
      DisjointBranchProgram.resultB opposite (F z) (S z) (H z)]) := by
  have ha := absorb_fp (hH.cons (erase_fp hF hS))
  have hu := (negative_units_fp hH).append hF
  have hb := absorb_fp ((petals_fp hS hH).append (erase_fp hu hS))
  exact ha.cons hb.singleton

end SantaClaus.Sparse
