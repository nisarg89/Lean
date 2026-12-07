import Algorithms.Complexity.Kuhn.WordPrograms.KuhnVertexPacket
import Algorithms.Complexity.Kuhn.Combinatorics.KuhnCellCoordinateExact
import Algorithms.Complexity.Kuhn.WordPrograms.KuhnNaturalVector

/-! Read all coordinates of a vertex from the same native state word used by the circuits. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnVertexWords
open FairDivision.Optimization Complexity RationalWordOpsFP UniformLaxProgramFP
open CRNT.Analysis.SpernerN

abbrev W := List Bool

def count (z : W) := KuhnMeshFrame.dim (pairFst (pairFst z)) + 1

def prepare (z : W) := pair (KuhnVertexPacket.install (pairFst z)) (pairSnd z)

noncomputable def vertex := (emit count KuhnCellCoordinateMachine.entry) ∘ prepare

theorem vertex_fp : vertex ∈ FP := by
  have fst := Cobham.fstBlock_mem_FP
  have prep : prepare ∈ FP := mem_FP_pair (mem_FP_comp fst KuhnVertexPacket.install_fp)
    Cobham.sndBlock_mem_FP
  have counts : UnaryFn count := ((KuhnMeshFrame.dim_unary.comp fst).comp fst).add (UnaryFn.const 1)
  exact mem_FP_comp prep (emit_fp counts KuhnCellCoordinateMachine.entry_fp)

/-- The native point is the exact nested vertex extended by zero to the full simplex. -/
theorem exact_vertex {d q : ℕ} (source : W) (j : Fin d) (c : Cell (j.val + 1) q)
    (k : Fin (j.val + 2)) :
    vertex (child (pair (KuhnMeshFrame.pack source d q)
        (kuhnRecursiveStateToList (some ⟨j,c⟩))) k.val) =
      block (List.ofFn (kuhnNestedPointAt d j (c.vertex k)).1) := by
  rw [vertex, Function.comp_apply]
  have install : prepare (child (pair (KuhnMeshFrame.pack source d q)
      (kuhnRecursiveStateToList (some ⟨j,c⟩))) k.val) = child (KuhnCellColumns.state source j c) k.val := by
    simp only [prepare, child, pairFst_pair, pairSnd_pair, KuhnVertexPacket.installed]
  rw [install]
  apply KuhnNaturalVector.emit_exact
  · simp [count, child, KuhnCellColumns.state, KuhnWordFieldSlices.ctx]
  · exact KuhnCellCoordinateExact.coordinate source j c k

end FairDivision.FE.MixedManna.KuhnVertexWords
