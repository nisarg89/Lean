import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnWordEOLInstance
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordCanonical
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedActiveEndpoint

/-!
# A raw End-of-Line word solution is a rainbow top cell

The total word pointers self-loop on rejected encodings and missing graph
edges. Exact coherence of the underlying partial pointers means that every
raw End-of-Line mismatch away from the external source is a one-sided active
Kuhn endpoint. The existing endpoint theorem turns that cell into a
panchromatic top simplex. This is mathematical recovery only, before any
uniform FP circuit implementation.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- Every noninitial raw EOL solution of the semantic word instance decodes
to a top-dimensional panchromatic Kuhn cell. -/
theorem KuhnNestedColoring.wordEOLSolution_retained_top_rainbow {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q)
    (w : EOLWord (kuhnNestedWordBits n q))
    (hsol : (C.wordEOLInstance hn hq).IsSolution w) :
    ∃ (j : Fin n) (c : Cell (j.val + 1) q),
      kuhnRecursiveStateWord (some ⟨j,c⟩) = w ∧
      j.val + 1 = n ∧
      isPanchromatic (C.color j).color c.simplexVerts := by
  change w ≠ kuhnRecursiveStateWord (none : KuhnRecursiveState n q) ∧
    (C.predecessorWordSpec (C.successorWordSpec w) ≠ w ∨
      C.successorWordSpec (C.predecessorWordSpec w) ≠ w) at hsol
  cases hdec : kuhnRecursiveStateFromWord? w with
  | none =>
      have hsucc := C.successorWordSpec_rejected w hdec
      have hpred := C.predecessorWordSpec_rejected w hdec
      rcases hsol.2 with hm | hm
      · exact False.elim (hm (by rw [hsucc, hpred]))
      · exact False.elim (hm (by rw [hpred, hsucc]))
  | some s =>
      have hcanon : kuhnRecursiveStateWord s = w :=
        kuhnRecursiveStateWord_of_accepted w s hdec
      rw [← hcanon] at hsol
      have hactiveMissing :
          ((∃ u : KuhnRecursiveState n q, KuhnNestedEdge C u s) ∨
            (∃ t : KuhnRecursiveState n q, KuhnNestedEdge C s t)) ∧
          ((¬ ∃ u : KuhnRecursiveState n q, KuhnNestedEdge C u s) ∨
            (¬ ∃ t : KuhnRecursiveState n q, KuhnNestedEdge C s t)) := by
        cases hsucc : C.successorState? s with
        | none =>
            cases hpred : C.predecessorState? s with
            | none =>
                have hsw := C.successorWordSpec_state_none s hsucc
                have hpw := C.predecessorWordSpec_state_none s hpred
                rcases hsol.2 with hm | hm
                · exact False.elim (hm (by rw [hsw, hpw]))
                · exact False.elim (hm (by rw [hpw, hsw]))
            | some u =>
                refine ⟨Or.inl ⟨u, C.predecessorState?_sound s u hpred⟩,
                  Or.inr ?_⟩
                exact (C.successorState?_eq_none_iff s).mp hsucc
        | some t =>
            cases hpred : C.predecessorState? s with
            | none =>
                refine ⟨Or.inr ⟨t, C.successorState?_sound s t hsucc⟩,
                  Or.inl ?_⟩
                exact (C.predecessorState?_eq_none_iff s).mp hpred
            | some u =>
                have ht : C.predecessorState? t = some s :=
                  (C.exactCoherentPointers s t).mp hsucc
                have hu : C.successorState? u = some s :=
                  (C.exactCoherentPointers u s).mpr hpred
                have hsw := C.successorWordSpec_state_some s t hsucc
                have hpw := C.predecessorWordSpec_state_some s u hpred
                have hpt := C.predecessorWordSpec_state_some t s ht
                have hsu := C.successorWordSpec_state_some u s hu
                rcases hsol.2 with hm | hm
                · exact False.elim (hm (by rw [hsw, hpt]))
                · exact False.elim (hm (by rw [hpw, hsu]))
      cases s with
      | none => exact False.elim (hsol.1 rfl)
      | some jc =>
          rcases jc with ⟨j, c⟩
          obtain ⟨hfull, hrainbow⟩ :=
            C.active_endpoint_top_rainbow hq j c
              hactiveMissing.1 hactiveMissing.2
          exact ⟨j,c,hcanon,hfull,hrainbow⟩


/-- Compatibility projection of the retained decoder theorem. -/
theorem KuhnNestedColoring.wordEOLSolution_top_rainbow {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q)
    (w : EOLWord (kuhnNestedWordBits n q))
    (hsol : (C.wordEOLInstance hn hq).IsSolution w) :
    ∃ (j : Fin n) (c : Cell (j.val + 1) q),
      j.val + 1 = n ∧ isPanchromatic (C.color j).color c.simplexVerts := by
  obtain ⟨j,c,_,hd,hc⟩ := C.wordEOLSolution_retained_top_rainbow hn hq w hsol
  exact ⟨j,c,hd,hc⟩

end FairDivision.FE
