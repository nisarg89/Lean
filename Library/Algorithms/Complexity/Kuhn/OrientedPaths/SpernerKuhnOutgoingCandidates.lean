import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnLocalEdgeAtoms
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropOptionConverse

/-!
# Constructive outgoing candidates for the nested Kuhn directed graph

Each source cell computes its negative lateral facet neighbors, its possible
positive rainbow lift, and its possible negative rainbow drop. The external
source computes its canonical first cell. The final Boolean test compares
these candidates with a proposed target's fixed-width canonical word.
Soundness and completeness against `KuhnNestedEdge` are separate theorems;
this compiled module defines the data functions without claiming them.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Negative ordinary doors that cross a same-dimensional facet. -/
def KuhnNestedColoring.outgoingLateralCandidates {n q : ℕ}
    (C : KuhnNestedColoring n q) (j : Fin n)
    (c : Cell (j.val + 1) q) : List (KuhnRecursiveState n q) :=
  (List.finRange (j.val + 2)).filterMap fun m =>
    if kuhnSignedFacetComparison (C.color j).color c m < 0 then
      (kuhnFacetNeighbor? c m).map (fun c' => some ⟨j, c'⟩)
    else none

/-- The unique possible upward edge, when a lower rainbow cell has a
positive ordinary door. -/
def KuhnNestedColoring.outgoingUpwardCandidate? {n q : ℕ}
    (C : KuhnNestedColoring n q) (j : Fin n)
    (c : Cell (j.val + 1) q) : Option (KuhnRecursiveState n q) :=
  if hj : j.val + 1 < n then
    if SpernerND.isPanchromatic (C.color j).color c.simplexVerts then
      match kuhnPositiveDoorComparison? (C.color j).color c with
      | some _ => some (some ⟨⟨j.val + 1, hj⟩, kuhnFaceLiftCellComputable c⟩)
      | none => none
    else none
  else none

/-- The unique possible downward edge, when the decoded lower rainbow cell
has a negative ordinary door. -/
def KuhnNestedColoring.outgoingDownwardCandidate? {n q : ℕ}
    (C : KuhnNestedColoring n q) (j : Fin n)
    (c : Cell (j.val + 1) q) : Option (KuhnRecursiveState n q) :=
  match kuhnDownwardCandidate? j c with
  | some (some ⟨k, lower⟩) =>
      if SpernerND.isPanchromatic (C.color k).color lower.simplexVerts then
        match kuhnNegativeDoorComparison? (C.color k).color lower with
        | some _ => some (some ⟨k, lower⟩)
        | none => none
      else none
  | _ => none

/-- The finite oriented candidate list from any recursive graph state. -/
def KuhnNestedColoring.outgoingCandidates {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnRecursiveState n q) :
    List (KuhnRecursiveState n q) :=
  match s with
  | none =>
      if hn : 0 < n then
        if hq : 0 < q then
          [some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩]
        else []
      else []
  | some ⟨j, c⟩ =>
      C.outgoingLateralCandidates j c ++
        (C.outgoingUpwardCandidate? j c).toList ++
        (C.outgoingDownwardCandidate? j c).toList

/-- Exact-word candidate membership test. Its equivalence to the directed
edge relation is the next proof obligation. -/
def KuhnNestedColoring.outgoingEdgeBool {n q : ℕ}
    (C : KuhnNestedColoring n q) (s t : KuhnRecursiveState n q) : Bool :=
  (C.outgoingCandidates s).any (fun u => kuhnStateWordEqBool u t)

/-- The Boolean edge test is exactly membership in the oriented list.
This theorem is independent of the later graph-relation proof. -/
theorem KuhnNestedColoring.outgoingEdgeBool_eq_true_iff_mem {n q : ℕ}
    (C : KuhnNestedColoring n q) (s t : KuhnRecursiveState n q) :
    C.outgoingEdgeBool s t = true ↔ t ∈ C.outgoingCandidates s := by
  simp only [KuhnNestedColoring.outgoingEdgeBool, List.any_eq_true]
  constructor
  · rintro ⟨u, hu, heq⟩
    have hut : u = t := (kuhnStateWordEqBool_eq_true_iff u t).mp heq
    simpa only [hut] using hu
  · intro ht
    exact ⟨t, ht, (kuhnStateWordEqBool_eq_true_iff t t).mpr rfl⟩

/-- Reverse the outgoing test to inspect an incoming proposed edge. -/
def KuhnNestedColoring.incomingEdgeBool {n q : ℕ}
    (C : KuhnNestedColoring n q) (s t : KuhnRecursiveState n q) : Bool :=
  C.outgoingEdgeBool t s

end FairDivision.FE
