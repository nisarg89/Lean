import Algorithms.Complexity.Kuhn.CircuitWitnesses.KuhnCircuitWitness
import Algorithms.Complexity.Kuhn.WordPrograms.KuhnVertexWords

/-! Interpret the actual End-of-Line reply as a rainbow top cell with exact vertex readback. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnTopWitness
open FairDivision.Optimization Complexity RationalWordOpsFP UniformLaxProgramFP
open CRNT.Analysis.SpernerN SpernerND GameTheory.Complexity.Backend

abbrev W := List Bool

theorem returned {d q : ℕ} (top : SpernerColoring (d + 1) q) (hq : 0 < q)
    (P : FPWordPointerPair) (x y : W)
    (hw : (P.ruler x).length = kuhnNestedWordBits (d + 1) q)
    (hp : ∀ v : W, v.length = kuhnNestedWordBits (d + 1) q →
      P.predecessor x v = (kuhnNestedColoringFromTop top).predecessorListSpec v)
    (hs : ∀ v : W, v.length = kuhnNestedWordBits (d + 1) q →
      P.successor x v = (kuhnNestedColoringFromTop top).successorListSpec v)
    (hy : rawEndOfLineRelation (KuhnCircuitWitness.circuit P x) y) :
    ∃ c : Cell (d + 1) q,
      kuhnRecursiveStateToList (some ⟨Fin.last d,c⟩) = kuhnFlipSourceBit y ∧
        isPanchromatic top.color c.simplexVerts := by
  obtain ⟨j, c, same, atTop, pan⟩ :=
    (KuhnCircuitWitness.retained (kuhnNestedColoringFromTop top) (Nat.succ_pos d) hq P x hw hp hs).2 y hy
  have last : j = Fin.last d := Fin.ext (by simpa only [Fin.val_last] using Nat.add_right_cancel atTop)
  cases last
  refine ⟨c, same, ?_⟩
  simpa only [kuhnNestedColoringFromTop, kuhnNestedColorAt, Fin.lastCases_last] using pan

theorem reads {d q : ℕ} (source : W) (c : Cell (d + 1) q) (k : Fin (d + 2)) :
    KuhnVertexWords.vertex (child (pair (KuhnMeshFrame.pack source (d + 1) q)
        (kuhnRecursiveStateToList (some ⟨Fin.last d,c⟩))) k.val) =
      block (List.ofFn (c.vertex k).1) := by
  simpa only [kuhnNestedPointAt, Fin.lastCases_last] using
    KuhnVertexWords.exact_vertex source (Fin.last d) c k

end FairDivision.FE.MixedManna.KuhnTopWitness
