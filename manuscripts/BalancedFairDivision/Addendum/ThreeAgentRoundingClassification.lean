import FairDivision.Finite.GraphCertificates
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

open FairDivision.Finite.GraphCertificates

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

def exceptional {items : ℕ} (support : Support items) (quota : Quotas items) : Bool :=
  decide (items = 4 ∧ rho quota = 0) &&
    ((List.finRange items).all fun item => (support item).val != 3) &&
    (List.finRange 3).any fun center =>
      decide (degree support center = 4 ∧ (quota center).val = 2) &&
      (List.finRange 3).all fun pos =>
        pos == center || decide (degree support pos = 2 ∧ (quota pos).val = 1)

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
