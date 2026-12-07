import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDownwardCandidateSound

/-!
# Soundness of the constructive downward outgoing candidate

The finite decoder identifies an upper source as the canonical lift of its
lower candidate. The lower rainbow test and negative comparison-door scan
then instantiate the graph's downward constructor.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Every emitted downward candidate is a genuine directed edge. -/
theorem KuhnNestedColoring.outgoingDownwardCandidate?_sound {n q : ℕ}
    (C : KuhnNestedColoring n q) (j : Fin n)
    (c : Cell (j.val + 1) q) (t : KuhnRecursiveState n q)
    (h : C.outgoingDownwardCandidate? j c = some t) :
    KuhnNestedEdge C (some ⟨j, c⟩) t := by
  cases hd : kuhnDownwardCandidate? j c with
  | none =>
      simp [KuhnNestedColoring.outgoingDownwardCandidate?, hd] at h
  | some u =>
      cases u with
      | none =>
          simp [KuhnNestedColoring.outgoingDownwardCandidate?, hd] at h
      | some s =>
          obtain ⟨k, lower⟩ := s
          by_cases hp : SpernerND.isPanchromatic
              (C.color k).color lower.simplexVerts
          · cases hm : kuhnNegativeDoorComparison? (C.color k).color lower with
            | none =>
                simp [KuhnNestedColoring.outgoingDownwardCandidate?,
                  hd, hp, hm] at h
            | some m =>
                have ht : t = some ⟨k, lower⟩ := by
                  simpa [KuhnNestedColoring.outgoingDownwardCandidate?,
                    hd, hp, hm] using h.symm
                obtain ⟨k0, hk0, lower0, ht0, hs⟩ :=
                  kuhnDownwardCandidate?_source_rep j c
                    (some ⟨k, lower⟩) hd
                have hsig : (⟨k0, lower0⟩ : KuhnNestedCell n q) =
                    ⟨k, lower⟩ :=
                  Option.some.inj ht0.symm
                obtain ⟨hk, hcell⟩ := Sigma.mk.inj_iff.mp hsig
                cases hk
                have hcell' : lower0 = lower := eq_of_heq hcell
                cases hcell'
                have hselected : kuhnNegativeDoor? (C.color k).color lower =
                    some m := by
                  rw [← kuhnNegativeDoorComparison?_eq]
                  exact hm
                have hneg : C.rawSignedPort ⟨k, (lower, m)⟩ < 0 :=
                  kuhnNegativeDoor?_sound (C.color k).color lower m hselected
                rw [ht, hs]
                exact KuhnNestedEdge.downward k hk0 lower m hp hneg
          · simp [KuhnNestedColoring.outgoingDownwardCandidate?, hd, hp] at h

end FairDivision.FE
