import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnOutgoingVertical

/-!
# Soundness of the constructive upward outgoing candidate

The computable upward branch returns a cell only when the lower cell is
rainbow, another face exists, and the direct comparison scan found a
positive ordinary door. These fields instantiate the graph's upward
constructor.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Every emitted upward candidate is a genuine directed edge. -/
theorem KuhnNestedColoring.outgoingUpwardCandidate?_sound {n q : ℕ}
    (C : KuhnNestedColoring n q) (j : Fin n)
    (c : Cell (j.val + 1) q) (t : KuhnRecursiveState n q)
    (h : C.outgoingUpwardCandidate? j c = some t) :
    KuhnNestedEdge C (some ⟨j, c⟩) t := by
  by_cases hj : j.val + 1 < n
  · by_cases hp : SpernerND.isPanchromatic
        (C.color j).color c.simplexVerts
    · cases hm : kuhnPositiveDoorComparison? (C.color j).color c with
      | none => simp [KuhnNestedColoring.outgoingUpwardCandidate?, hj, hp, hm] at h
      | some m =>
          have htarget : t =
              some ⟨⟨j.val + 1, hj⟩, kuhnFaceLiftCellComputable c⟩ := by
            simpa [KuhnNestedColoring.outgoingUpwardCandidate?, hj, hp, hm]
              using h.symm
          have hselected : kuhnPositiveDoor? (C.color j).color c = some m := by
            rw [← kuhnPositiveDoorComparison?_eq]
            exact hm
          have hpos : 0 < C.rawSignedPort ⟨j, (c, m)⟩ :=
            kuhnPositiveDoor?_sound (C.color j).color c m hselected
          subst t
          simpa only [kuhnFaceLiftCellComputable_eq] using
            (KuhnNestedEdge.upward j hj c m hp hpos)
    · simp [KuhnNestedColoring.outgoingUpwardCandidate?, hj, hp] at h
  · simp [KuhnNestedColoring.outgoingUpwardCandidate?, hj] at h

end FairDivision.FE
