import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnRawCandidateOrder
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnOutgoingCandidates
import Mathlib.Tactic

/-! The exact raw slot order for the nested Kuhn directed graph. -/
set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnOrientedAttemptTM2

open FairDivision.FE CRNT.Analysis.SpernerN

/-- Raw directed attempts retain the original facet enumeration and both
vertical entries. Their filtered list is exactly `outgoingCandidates`. -/
def rawOutgoing {n q : ℕ} (C : KuhnNestedColoring n q) (s : KuhnRecursiveState n q) :
    List (Option (KuhnRecursiveState n q)) :=
  match s with
  | none => kuhnRawLocalCandidates none
  | some ⟨j,c⟩ => [none] ++ ((List.finRange (j.val + 2)).map fun m =>
      if kuhnSignedFacetComparison (C.color j).color c m < 0 then
        (kuhnFacetNeighbor? c m).map (fun c' => some ⟨j,c'⟩) else none) ++
      [C.outgoingUpwardCandidate? j c,C.outgoingDownwardCandidate? j c]

theorem rawOutgoing_filter {n q : ℕ} (C : KuhnNestedColoring n q) (s : KuhnRecursiveState n q) :
    (rawOutgoing C s).filterMap id = C.outgoingCandidates s := by
  cases s with
  | none =>
      by_cases hn : 0 < n <;> by_cases hq : 0 < q <;>
        simp [rawOutgoing,kuhnRawLocalCandidates,KuhnNestedColoring.outgoingCandidates,hn,hq]
  | some s =>
      rcases s with ⟨j,c⟩
      simp [rawOutgoing,KuhnNestedColoring.outgoingCandidates,
        KuhnNestedColoring.outgoingLateralCandidates,List.filterMap_append,List.filterMap_map,
        List.append_assoc] <;>
        cases C.outgoingUpwardCandidate? j c <;>
        cases C.outgoingDownwardCandidate? j c <;> rfl

theorem rawOutgoing_length_le {n q : ℕ} (C : KuhnNestedColoring n q) (s : KuhnRecursiveState n q) :
    (rawOutgoing C s).length ≤ n + 4 := by
  cases s with
  | none => simp [rawOutgoing,kuhnRawLocalCandidates]
  | some s => rcases s with ⟨j,c⟩; have := j.isLt; simp [rawOutgoing] <;> omega

end FairDivision.FE.SpernerKuhnOrientedAttemptTM2
