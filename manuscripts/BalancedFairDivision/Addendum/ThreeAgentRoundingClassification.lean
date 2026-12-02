import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite three-position rounding classification

An allowed set is encoded by its omitted position, or by `3` if it contains all
three positions. The fractional part is encoded by `rho = 3 * theta`.
This file checks graph certificates, not topology of geometric realizations.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ThreeAgentRoundingClassification

private def words (alphabet : ℕ) : (length : ℕ) → List (Fin length → Fin alphabet)
  | 0 => [Fin.elim0]
  | length + 1 => (List.finRange alphabet).flatMap fun head =>
      (words alphabet length).map (Fin.cons head)

theorem mem_words {alphabet length : ℕ} (word : Fin length → Fin alphabet) :
    word ∈ words alphabet length := by
  induction length with
  | zero =>
    have equal : word = Fin.elim0 := funext fun index => Fin.elim0 index
    simp [words, equal]
  | succ length ih =>
    apply List.mem_flatMap.mpr
    refine ⟨word 0, by simp, List.mem_map.mpr ⟨Fin.tail word, ih _, ?_⟩⟩
    exact Fin.cons_self_tail word

abbrev Support (items : ℕ) := Fin items → Fin 4
abbrev Quotas (items : ℕ) := Fin 3 → Fin items
abbrev Assignment (items : ℕ) := Fin items → Fin 3

def allows (code : Fin 4) (pos : Fin 3) : Bool := code.val != pos.val

def degree {items : ℕ} (support : Support items) (pos : Fin 3) : ℕ :=
  ((List.finRange items).filter fun item => allows (support item) pos).length

def quotaSum {items : ℕ} (quota : Quotas items) : ℕ :=
  (List.finRange 3).foldl (fun total pos => total + (quota pos).val) 0

def rho {items : ℕ} (quota : Quotas items) : ℕ := items - quotaSum quota

def admissible {items : ℕ} (support : Support items) (quota : Quotas items) : Bool :=
  decide (1 ≤ items ∧ items ≤ 4 ∧ quotaSum quota ≤ items ∧ rho quota ≤ 2 ∧
    (List.finRange 3).foldl (fun total pos => total + degree support pos) 0 ≤ items + 4) &&
    (List.finRange 3).all fun pos =>
      let mass := 3 * (quota pos).val + rho quota
      decide (0 < mass ∧ mass < 3 * degree support pos)

def vertices {items : ℕ} (support : Support items) (quota : Quotas items) :
    List (Assignment items) :=
  (words 3 items).filter fun owner =>
    ((List.finRange items).all fun item => allows (support item) (owner item)) &&
    (List.finRange 3).all fun pos =>
      let size := ((List.finRange items).filter fun item => owner item == pos).length
      decide ((quota pos).val ≤ size ∧
        size ≤ (quota pos).val + (if rho quota = 0 then 0 else 1))

def oneClose {items : ℕ} (left right : Assignment items) : Bool :=
  (List.finRange 3).all fun pos =>
    let lost := ((List.finRange items).filter fun item =>
      left item == pos && right item != pos).length
    let gained := ((List.finRange items).filter fun item =>
      right item == pos && left item != pos).length
    decide (lost ≤ 1 ∧ gained ≤ 1)

private def equalOwner {items : ℕ} (left right : Assignment items) : Bool :=
  (List.finRange items).all fun item => left item == right item

def edge {items : ℕ} (left right : Assignment items) : Bool :=
  !equalOwner left right && oneClose left right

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

def exceptional {items : ℕ} (support : Support items) (quota : Quotas items) : Bool :=
  decide (items = 4 ∧ rho quota = 0) &&
    ((List.finRange items).all fun item => (support item).val != 3) &&
    (List.finRange 3).any fun center =>
      decide (degree support center = 4 ∧ (quota center).val = 2) &&
      (List.finRange 3).all fun pos =>
        pos == center || decide (degree support pos = 2 ∧ (quota pos).val = 1)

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

private def check {items : ℕ} (support : Support items) (quota : Quotas items) : Bool :=
  if admissible support quota then
    let graph := vertices support quota
    connected edge graph &&
      if exceptional support quota then square edge graph else reduces edge graph.length graph
  else true

private def checkBlock (items : ℕ) (head : Fin 4) : Bool :=
  (words 4 items).all fun tail =>
    (words (items + 1) 3).all fun quota => check (Fin.cons head tail) quota

section Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem checkOne : ∀ head, checkBlock 0 head = true := by decide +kernel
private theorem checkTwo : ∀ head, checkBlock 1 head = true := by decide +kernel
private theorem checkThree : ∀ head, checkBlock 2 head = true := by decide +kernel
private theorem checkFour : ∀ head, checkBlock 3 head = true := by decide +kernel

end Enumeration

private theorem check_complete {items : ℕ} (support : Support items) (quota : Quotas items)
    (positive : 1 ≤ items) (bounded : items ≤ 4) : check support quota = true := by
  cases items with
  | zero => omega
  | succ tail =>
    have small : tail = 0 ∨ tail = 1 ∨ tail = 2 ∨ tail = 3 := by omega
    have block : checkBlock tail (support 0) = true := by
      rcases small with rfl | rfl | rfl | rfl
      · exact checkOne _
      · exact checkTwo _
      · exact checkThree _
      · exact checkFour _
    have row := List.all_eq_true.mp block (Fin.tail support) (mem_words _)
    simpa only [Fin.cons_self_tail] using List.all_eq_true.mp row quota (mem_words _)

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

/-- Every admissible rounding graph is connected. The exceptional case passes
the exact square test; all other cases admit connected-link attachments. -/
theorem three_round {items : ℕ} (support : Support items) (quota : Quotas items)
    (positive : 1 ≤ items) (bounded : items ≤ 4) (valid : admissible support quota = true) :
    Rooted edge (vertices support quota) ∧
      (if exceptional support quota then square edge (vertices support quota) = true
        else Attachment edge (vertices support quota)) := by
  have checked := check_complete support quota positive bounded
  simp only [check, valid, ite_true, Bool.and_eq_true] at checked
  refine ⟨connected_sound checked.1, ?_⟩
  by_cases kind : exceptional support quota = true
  · rw [ite_eq_left kind]
    simpa only [ite_eq_left kind] using checked.2
  · have good : reduces edge (vertices support quota).length (vertices support quota) = true := by
      simpa only [ite_eq_right kind] using checked.2
    rw [ite_eq_right kind]
    exact reduces_sound _ good


end FairDivision.BF.Addendum.ThreeAgentRoundingClassification
