import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedGraphCoherence
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedActiveEndpoint

/-!
# Finite End-of-Line endpoint of the recursive Kuhn graph

The canonical external source, exact pointer coherence, and finite EOL parity
produce a top-dimensional rainbow cell. This is a mathematical existence
certificate. Uniform polynomial-time circuit construction is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- The recursive directed Kuhn graph has a top-dimensional rainbow
endpoint for positive dimension and grid scale. -/
theorem KuhnNestedColoring.exists_top_rainbow_from_eol {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q) :
    ∃ (j : Fin n) (c : Cell (j.val + 1) q),
      j.val + 1 = n ∧
      isPanchromatic (C.color j).color c.simplexVerts := by
  classical
  letI : Finite (KuhnRecursiveState n q) := finite_kuhnRecursiveState n q
  letI : Fintype (KuhnRecursiveState n q) := Fintype.ofFinite _
  have hsource : C.predecessorState? none = none :=
    C.source_predecessorState?_none
  have hout : C.successorState? none ≠ none := by
    rw [C.source_successorState?_canonical hn hq]
    simp
  obtain ⟨t, htne, hpred, hsucc⟩ := exists_active_sink_of_active_source
    C.successorState? C.predecessorState? C.exactCoherentPointers
      none hsource hout
  cases t with
  | none => exact False.elim (htne rfl)
  | some jc =>
      rcases jc with ⟨j, c⟩
      have hin : ∃ s : KuhnRecursiveState n q,
          KuhnNestedEdge C s (some ⟨j, c⟩) := by
        cases hp : C.predecessorState? (some ⟨j, c⟩) with
        | none => exact False.elim (hpred hp)
        | some s =>
            exact ⟨s, C.predecessorState?_sound (some ⟨j, c⟩) s hp⟩
      have hmissing : ¬ ∃ u : KuhnRecursiveState n q,
          KuhnNestedEdge C (some ⟨j, c⟩) u :=
        (C.successorState?_eq_none_iff (some ⟨j, c⟩)).mp hsucc
      obtain ⟨hfull, hrainbow⟩ := C.active_endpoint_top_rainbow
        hq j c (Or.inl hin) (Or.inr hmissing)
      exact ⟨j, c, hfull, hrainbow⟩

end FairDivision.FE
