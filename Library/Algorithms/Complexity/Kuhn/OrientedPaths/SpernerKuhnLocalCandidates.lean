import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropOption
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftComputable
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighbor
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnRecursiveState
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnOneSource
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedRelation
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighborReverse

/-!
# Explicit bounded local neighbor candidates for the nested Kuhn graph

For each tagged cell, enumerate one candidate per facet, at most one upper
lift, and at most one lower zero-facet drop. Also include the external source
as a potential neighbor. The theorems below show that every directed edge
appears in both endpoint candidate lists; the next module connects this list
to `KuhnLocalCandidateSearch`. The FE label/sign test and FP cost are separate.

The finite candidate list is checked independently of the later Boolean edge
test and uniform running-time certificate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- One candidate per facet with an actual adjacent Kuhn cell. -/
def kuhnLateralCandidates {n q : ℕ}
    (j : Fin n) (c : Cell (j.val + 1) q) :
    List (KuhnRecursiveState n q) :=
  (List.finRange (j.val + 2)).filterMap fun m =>
    (kuhnFacetNeighbor? c m).map (fun c' => some ⟨j, c'⟩)

/-- The only possible upper vertical neighbor of a tagged cell. -/
def kuhnUpwardCandidate? {n q : ℕ}
    (j : Fin n) (c : Cell (j.val + 1) q) :
    Option (KuhnRecursiveState n q) :=
  if hj : j.val + 1 < n then
    some (some ⟨⟨j.val + 1, hj⟩, kuhnFaceLiftCellComputable c⟩)
  else none

/-- The only possible lower vertical neighbor, obtained by finite testing
and the explicit computable face-drop decoder. -/
def kuhnDownwardCandidate? {n q : ℕ}
    (j : Fin n) (c : Cell (j.val + 1) q) :
    Option (KuhnRecursiveState n q) :=
  if hj : 0 < j.val then
    let k : Fin n := ⟨j.val - 1, by omega⟩
    have hdim : j.val + 1 = k.val + 2 := by
      dsimp [k]
      omega
    let upper : Cell (k.val + 2) q :=
      cast (congrArg (fun d => Cell d q) hdim) c
    (kuhnFaceDrop? upper).map (fun lower => some ⟨k, lower⟩)
  else none

/-- A local list containing every potential graph neighbor. The source
candidate is included for every tagged cell, then rejected by the later
edge test except at the prescribed one-dimensional first cell. -/
def kuhnLocalNeighborCandidates {n q : ℕ}
    (s : KuhnRecursiveState n q) : List (KuhnRecursiveState n q) :=
  match s with
  | none =>
      if hn : 0 < n then
        if hq : 0 < q then
          [some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩]
        else []
      else []
  | some ⟨j, c⟩ =>
      none :: kuhnLateralCandidates j c ++
        (kuhnUpwardCandidate? j c).toList ++
        (kuhnDownwardCandidate? j c).toList

/-- The lateral list has at most one candidate per facet. -/
theorem kuhnLateralCandidates_length_le {n q : ℕ}
    (j : Fin n) (c : Cell (j.val + 1) q) :
    (kuhnLateralCandidates j c).length ≤ j.val + 2 := by
  simpa only [kuhnLateralCandidates, List.length_finRange] using
    (List.length_filterMap_le
    (fun m : Fin (j.val + 2) =>
      (kuhnFacetNeighbor? c m).map
        (fun c' => (some ⟨j, c'⟩ : KuhnRecursiveState n q)))
    (List.finRange (j.val + 2)))

/-- A tagged cell's potential-neighbor list has linear length in its face
dimension, independent of the total grid size. -/
theorem kuhnLocalNeighborCandidates_length_cell_le {n q : ℕ}
    (j : Fin n) (c : Cell (j.val + 1) q) :
    (kuhnLocalNeighborCandidates (some ⟨j, c⟩)).length ≤ j.val + 5 := by
  have hl := kuhnLateralCandidates_length_le j c
  have hu := Option.length_toList_le (o := kuhnUpwardCandidate? j c)
  have hd := Option.length_toList_le (o := kuhnDownwardCandidate? j c)
  simp only [kuhnLocalNeighborCandidates, List.length_cons, List.length_append]
  omega

/-- A successful facet move appears in the finite lateral candidate list. -/
theorem kuhnLateralCandidates_mem {n q : ℕ}
    (j : Fin n) (c c' : Cell (j.val + 1) q)
    (m : Fin (j.val + 2))
    (h : kuhnFacetNeighbor? c m = some c') :
    some ⟨j, c'⟩ ∈ kuhnLateralCandidates j c := by
  apply List.mem_filterMap.mpr
  refine ⟨m, List.mem_finRange m, ?_⟩
  simp [h]

/-- The explicit lower candidate decodes a canonical lift. This is the
representation bridge for both directions of a vertical graph edge. -/
theorem kuhnDownwardCandidate?_lift {n q : ℕ}
    (j : Fin n) (hj : j.val + 1 < n)
    (c : Cell (j.val + 1) q) :
    kuhnDownwardCandidate? ⟨j.val + 1, hj⟩ (kuhnFaceLiftCell c) =
      some (some ⟨j, c⟩) := by
  simp [kuhnDownwardCandidate?, kuhnFaceDrop?_lift]

/-- Every directed edge's target is among the source state's explicit local
candidates. The source constructor, lateral move, and two vertical moves
exhaust the graph relation. -/
theorem KuhnNestedEdge.target_mem_localCandidates {n q : ℕ}
    {C : KuhnNestedColoring n q}
    {s t : KuhnRecursiveState n q} (h : KuhnNestedEdge C s t) :
    t ∈ kuhnLocalNeighborCandidates s := by
  cases h with
  | source hn hq =>
      simp [kuhnLocalNeighborCandidates, hn, hq]
  | lateral j c c' m _ hn =>
      simp only [kuhnLocalNeighborCandidates, List.mem_cons]
      right
      apply List.mem_append.mpr
      left
      exact List.mem_append.mpr
        (Or.inl (kuhnLateralCandidates_mem j c c' m hn))
  | upward j hj c m _ _ =>
      simp [kuhnLocalNeighborCandidates, kuhnUpwardCandidate?, hj,
        kuhnFaceLiftCellComputable_eq]
  | downward j hj c m _ _ =>
      simp [kuhnLocalNeighborCandidates, kuhnDownwardCandidate?_lift j hj c]

/-- Every directed edge's source is also among the target state's explicit
local candidates; lateral reversibility and drop-after-lift handle the two
nontrivial cases. -/
theorem KuhnNestedEdge.source_mem_localCandidates {n q : ℕ}
    {C : KuhnNestedColoring n q}
    {s t : KuhnRecursiveState n q} (h : KuhnNestedEdge C s t) :
    s ∈ kuhnLocalNeighborCandidates t := by
  cases h with
  | source hn hq =>
      simp [kuhnLocalNeighborCandidates]
  | lateral j c c' m _ hn =>
      obtain ⟨m', hrev⟩ := kuhnFacetNeighbor?_reverse c c' m hn
      simp only [kuhnLocalNeighborCandidates, List.mem_cons]
      right
      apply List.mem_append.mpr
      left
      exact List.mem_append.mpr
        (Or.inl (kuhnLateralCandidates_mem j c' c m' hrev))
  | upward j hj c m _ _ =>
      simp [kuhnLocalNeighborCandidates, kuhnDownwardCandidate?_lift j hj c]
  | downward j hj c m _ _ =>
      simp [kuhnLocalNeighborCandidates, kuhnUpwardCandidate?, hj,
        kuhnFaceLiftCellComputable_eq]

end FairDivision.FE
