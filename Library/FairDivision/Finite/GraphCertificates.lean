import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic

/-! Finite walks, connected-link attachment certificates, and their Boolean checkers. -/

set_option autoImplicit false

namespace FairDivision.Finite.GraphCertificates

private def visit {α : Type*} [DecidableEq α] (adjacent : α → α → Bool)
    (graph : List α) : ℕ → List α → List α → List α
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | fuel + 1, seen, prior :: pending =>
      let fresh := graph.filter fun vertex => decide (vertex ∉ seen) && adjacent prior vertex
      visit adjacent graph fuel (seen ++ fresh) (pending ++ fresh)

def connected {α : Type*} [DecidableEq α] (adjacent : α → α → Bool)
    (vertices : List α) : Bool :=
  match vertices with
  | [] => false
  | first :: _ =>
    let reached := visit adjacent vertices vertices.length [first] [first]
    vertices.all fun vertex => decide (vertex ∈ reached)

private def without {α : Type*} [DecidableEq α] (vertex : α) (vertices : List α) : List α :=
  vertices.filter fun other => decide (other ≠ vertex)

def reduces {α : Type*} [DecidableEq α] (adjacent : α → α → Bool) : ℕ → List α → Bool
  | _, [_] => true
  | 0, _ => false
  | fuel + 1, vertices => vertices.any fun vertex =>
      let rest := without vertex vertices
      connected adjacent (rest.filter (adjacent vertex)) && reduces adjacent fuel rest

/-- In this ordering there are exactly the four sides and neither diagonal. -/
def CycleOrder {α : Type*} (adjacent : α → α → Bool) (first second third fourth : α) : Prop :=
  first ≠ third ∧ second ≠ fourth ∧ adjacent first second = true ∧
    adjacent second third = true ∧ adjacent third fourth = true ∧
    adjacent fourth first = true ∧ adjacent first third = false ∧ adjacent second fourth = false

instance {α : Type*} [DecidableEq α] (adjacent : α → α → Bool)
    (first second third fourth : α) : Decidable (CycleOrder adjacent first second third fourth) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def square {α : Type*} [DecidableEq α] (adjacent : α → α → Bool) : List α → Bool
  | [first, second, third, fourth] =>
      decide (CycleOrder adjacent first second third fourth ∨
        CycleOrder adjacent first third second fourth ∨
        CycleOrder adjacent first second fourth third)
  | _ => false

inductive WalkWithin {α : Type*} (adjacent : α → α → Bool) (graph : List α)
    (root : α) : α → Prop where
  | start : root ∈ graph → WalkWithin adjacent graph root root
  | step {prior vertex : α} : WalkWithin adjacent graph root prior → vertex ∈ graph →
      adjacent prior vertex = true → WalkWithin adjacent graph root vertex

def Rooted {α : Type*} (adjacent : α → α → Bool) (graph : List α) : Prop :=
  ∃ root ∈ graph, ∀ vertex ∈ graph, WalkWithin adjacent graph root vertex

private theorem visit_sound {α : Type*} [DecidableEq α] (adjacent : α → α → Bool)
    (graph : List α) (root : α) (fuel : ℕ) (seen pending : List α)
    (seenLegal : ∀ vertex ∈ seen, WalkWithin adjacent graph root vertex)
    (pendingLegal : ∀ vertex ∈ pending, WalkWithin adjacent graph root vertex) :
    ∀ vertex ∈ visit adjacent graph fuel seen pending, WalkWithin adjacent graph root vertex := by
  induction fuel generalizing seen pending with
  | zero => exact seenLegal
  | succ fuel ih =>
    cases pending with
    | nil => exact seenLegal
    | cons prior rest =>
      have priorWalk := pendingLegal prior (by simp)
      let fresh := graph.filter fun vertex => decide (vertex ∉ seen) && adjacent prior vertex
      have freshLegal : ∀ vertex ∈ fresh, WalkWithin adjacent graph root vertex := by
        intro vertex member
        obtain ⟨inside, accepted⟩ := List.mem_filter.mp member
        simp only [Bool.and_eq_true] at accepted
        exact .step priorWalk inside accepted.2
      change ∀ vertex ∈ visit adjacent graph fuel (seen ++ fresh) (rest ++ fresh), _
      apply ih
      · intro vertex member
        rcases List.mem_append.mp member with old | new
        · exact seenLegal vertex old
        · exact freshLegal vertex new
      · intro vertex member
        rcases List.mem_append.mp member with old | new
        · exact pendingLegal vertex (List.mem_cons_of_mem _ old)
        · exact freshLegal vertex new

theorem connected_sound {α : Type*} [DecidableEq α] {adjacent : α → α → Bool}
    {graph : List α} (accepted : connected adjacent graph = true) : Rooted adjacent graph := by
  cases graph with
  | nil => simp [connected] at accepted
  | cons first rest =>
    refine ⟨first, by simp, ?_⟩
    intro vertex member
    have reached := List.all_eq_true.mp accepted vertex member
    have initial : ∀ seed ∈ [first], WalkWithin adjacent (first :: rest) first seed := by
      intro seed atSeed
      have equal : seed = first := by simpa using atSeed
      subst seed
      exact .start (by simp)
    exact visit_sound adjacent (first :: rest) first (first :: rest).length [first] [first]
      initial initial vertex (of_decide_eq_true reached)

/-- Build from a single vertex by adding a vertex with a nonempty connected
neighbor graph in the already built induced subgraph. -/
inductive Attachment {α : Type*} [DecidableEq α] (adjacent : α → α → Bool) :
    List α → Prop where
  | point (vertex : α) : Attachment adjacent [vertex]
  | attach {graph : List α} (vertex : α) : vertex ∈ graph →
      Rooted adjacent ((without vertex graph).filter (adjacent vertex)) →
      Attachment adjacent (without vertex graph) → Attachment adjacent graph

theorem reduces_sound {α : Type*} [DecidableEq α] {adjacent : α → α → Bool}
    (fuel : ℕ) {graph : List α} (accepted : reduces adjacent fuel graph = true) :
    Attachment adjacent graph := by
  induction fuel generalizing graph with
  | zero =>
    rcases graph with _ | ⟨first, _ | ⟨second, rest⟩⟩
    · simp [reduces] at accepted
    · exact .point first
    · simp [reduces] at accepted
  | succ fuel ih =>
    rcases graph with _ | ⟨first, _ | ⟨second, rest⟩⟩
    · simp [reduces] at accepted
    · exact .point first
    · have choices : (first :: second :: rest).any (fun vertex =>
          connected adjacent ((without vertex (first :: second :: rest)).filter (adjacent vertex)) &&
            reduces adjacent fuel (without vertex (first :: second :: rest))) = true := accepted
      obtain ⟨vertex, member, good⟩ := List.any_eq_true.mp choices
      simp only [Bool.and_eq_true] at good
      obtain ⟨link, smaller⟩ := good
      exact .attach vertex member (connected_sound link) (ih smaller)

end FairDivision.Finite.GraphCertificates
