import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnLocalCandidates
import Mathlib.Tactic

/-! A raw attempt schedule whose successful entries are exactly the public
local candidate list, with its existing order and multiplicities. A failed
facet attempt does not consume an ordinal in the filtered public list. -/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

def kuhnRawLocalCandidates {n q : ℕ} (s : KuhnRecursiveState n q) :
    List (Option (KuhnRecursiveState n q)) :=
  match s with
  | none => [if hn : 0 < n then
      if hq : 0 < q then some (some ⟨⟨0,hn⟩,kuhnOneSourceCell q hq⟩) else none
      else none]
  | some ⟨j,c⟩ =>
      [some none] ++ ((List.finRange (j.val + 2)).map fun m =>
        (kuhnFacetNeighbor? c m).map (fun c' => some ⟨j,c'⟩)) ++
        [kuhnUpwardCandidate? j c,kuhnDownwardCandidate? j c]

/-- Filtering is stable; neither rejected moves nor duplicate successful
neighbors change the intended public ordinal convention. -/
theorem kuhnRawLocalCandidates_filter {n q : ℕ} (s : KuhnRecursiveState n q) :
    (kuhnRawLocalCandidates s).filterMap id = kuhnLocalNeighborCandidates s := by
  cases s with
  | none =>
      by_cases hn : 0 < n <;> by_cases hq : 0 < q <;>
        simp [kuhnRawLocalCandidates,kuhnLocalNeighborCandidates,hn,hq]
  | some s =>
      rcases s with ⟨j,c⟩
      simp [kuhnRawLocalCandidates,kuhnLocalNeighborCandidates,
        kuhnLateralCandidates,List.filterMap_append,List.filterMap_map,
        List.append_assoc] <;>
        cases kuhnUpwardCandidate? j c <;>
          cases kuhnDownwardCandidate? j c <;> rfl

theorem kuhnRawLocalCandidates_length {n q : ℕ} (s : KuhnRecursiveState n q) :
    (kuhnRawLocalCandidates s).length = match s with | none => 1 | some ⟨j,_⟩ => j.val + 5 := by
  cases s with
  | none => simp [kuhnRawLocalCandidates]
  | some s => rcases s with ⟨j,c⟩; simp [kuhnRawLocalCandidates]

theorem kuhnRawLocalCandidates_length_le {n q : ℕ} (s : KuhnRecursiveState n q) :
    (kuhnRawLocalCandidates s).length ≤ n + 4 := by
  rw [kuhnRawLocalCandidates_length]
  cases s with
  | none => simp
  | some s =>
      rcases s with ⟨j,c⟩
      dsimp only
      have := j.isLt
      omega

/-- Online ordinal selection consumes an index only after a successful
attempt. This is the state transition implemented by the natural-word
selector, independently of the candidate geometry. -/
def kuhnSelectSuccessful {α : Type} : List (Option α) → ℕ → Option α
  | [], _ => none
  | none :: rest, k => kuhnSelectSuccessful rest k
  | some a :: _, 0 => some a
  | some _ :: rest, k + 1 => kuhnSelectSuccessful rest k

theorem kuhnSelectSuccessful_eq_get {α : Type} (xs : List (Option α)) (k : ℕ) :
    kuhnSelectSuccessful xs k = (xs.filterMap id)[k]? := by
  induction xs generalizing k with
  | nil => simp [kuhnSelectSuccessful]
  | cons a xs ih =>
      cases a with
      | none => simp [kuhnSelectSuccessful,ih]
      | some a => cases k <;> simp [kuhnSelectSuccessful,ih]

/-- The machine's successful-attempt index is the original mathematical
candidate-list index, including after any number of failed facet moves. -/
theorem kuhnSelectSuccessful_local {n q : ℕ} (s : KuhnRecursiveState n q) (k : ℕ) :
    kuhnSelectSuccessful (kuhnRawLocalCandidates s) k =
      (kuhnLocalNeighborCandidates s)[k]? := by
  rw [kuhnSelectSuccessful_eq_get,kuhnRawLocalCandidates_filter]

end FairDivision.FE
