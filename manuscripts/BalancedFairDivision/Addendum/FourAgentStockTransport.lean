import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card

/-!
# Even interval translation for the four-agent construction

The common stock has `2 * block + 1` items. The outer items of the old and
new stocks are separate from the common stock. This file addresses the finite
stock transport; realization in the binary flag complexes and the subsequent
four-agent equivariant topology are separate steps.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.FourAgentStockTransport

abbrev Cycle (block : ℕ) := ZMod (2 * block + 1)

/-- The flag-complex edge condition, pointwise on the two positions. -/
def OneClose {Item : Type*} [DecidableEq Item] (left right : Fin 2 → Finset Item) : Prop :=
  ∀ row, (left row \ right row).card ≤ 1 ∧ (right row \ left row).card ≤ 1

def complete {Item : Type*} [DecidableEq Item] (core : Fin 2 → Finset Item)
    (hole outer : Item) (holeRow : Fin 2) (row : Fin 2) : Finset Item :=
  insert (if row = holeRow then hole else outer) (core row)

theorem completion_clique {Item : Type*} [DecidableEq Item]
    (core : Fin 2 → Finset Item) (hole oldOuter newOuter : Item) (left right : Fin 2) :
    OneClose (complete core hole oldOuter left) (complete core hole newOuter right) := by
  intro row
  have bound (first second : Item) :
      (insert first (core row) \ insert second (core row)).card ≤ 1 := by
    calc
      _ ≤ ({first} : Finset Item).card := Finset.card_le_card (by
        intro item hitem
        rw [Finset.mem_sdiff, Finset.mem_insert] at hitem
        exact Finset.mem_singleton.mpr (hitem.1.resolve_right
          (fun hc => hitem.2 (Finset.mem_insert_of_mem hc))))
      _ = 1 := Finset.card_singleton _
  exact ⟨bound _ _, bound _ _⟩

def holeAt (block step : ℕ) (start : Cycle block) : Cycle block :=
  start + (step : Cycle block) * (block : Cycle block)

def followingAt (step : ℕ) (first : Fin 2) : Fin 2 :=
  first + ⟨step % 2, Nat.mod_lt _ (by decide)⟩

theorem holeAt_succ (block step : ℕ) (start : Cycle block) :
    holeAt block (step + 1) start = holeAt block step start + (block : Cycle block) := by
  simp [holeAt, Nat.cast_add, add_mul, add_assoc]

theorem two_moves (block : ℕ) (hole : Cycle block) :
    hole + (block : Cycle block) + (block : Cycle block) = hole - 1 := by
  have modulus : (2 : Cycle block) * (block : Cycle block) + 1 = 0 := by
    exact_mod_cast ZMod.natCast_self (2 * block + 1)
  have expanded : (block : Cycle block) + (block : Cycle block) + 1 = 0 :=
    (congrArg (fun value : Cycle block => value + 1) (two_mul (block : Cycle block))).symm.trans
      modulus
  apply eq_sub_iff_add_eq.mpr
  calc
    _ = hole + (((block : Cycle block) + (block : Cycle block)) + 1) := by ac_rfl
    _ = hole := (congrArg (fun value => hole + value) expanded).trans (add_zero hole)

theorem half_loop_end (block : ℕ) (start : Cycle block) (first : Fin 2) :
    holeAt block (2 * block + 1) start = start ∧
      followingAt (2 * block + 1) first = first + 1 := by
  constructor
  · simp [holeAt]
  · apply Fin.ext
    change (first.val + (2 * block + 1) % 2) % 2 = (first.val + 1) % 2
    omega

theorem followingAt_succ (step : ℕ) (first : Fin 2) :
    followingAt (step + 1) first = followingAt step first + 1 := by
  apply Fin.ext
  change (first.val + (step + 1) % 2) % 2 = ((first.val + step % 2) % 2 + 1) % 2
  omega

def arc {block : ℕ} (start : Cycle block) (length : ℕ) : Finset (Cycle block) :=
  (Finset.range length).image fun offset : ℕ => start + (offset : Cycle block)

private theorem arc_first {block : ℕ} (start : Cycle block) (length : ℕ) :
    arc start (length + 1) = insert start (arc (start + 1) length) := by
  ext item
  simp only [arc, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨offset, bound, rfl⟩
    cases offset with
    | zero => exact Or.inl (by simp)
    | succ offset =>
      right
      refine ⟨offset, by omega, ?_⟩
      rw [Nat.cast_succ]
      ac_rfl
  · rintro (rfl | ⟨offset, bound, rfl⟩)
    · exact ⟨0, by omega, by simp⟩
    · refine ⟨offset + 1, by omega, ?_⟩
      rw [Nat.cast_succ]
      ac_rfl

private theorem arc_last {block : ℕ} (start : Cycle block) (length : ℕ) :
    arc start (length + 1) = insert (start + (length : Cycle block)) (arc start length) := by
  unfold arc
  rw [Finset.range_add_one, Finset.image_insert]

private theorem eq_other {row following : Fin 2} (different : row ≠ following) :
    row = following + 1 := by
  have rowBound := row.isLt
  have followingBound := following.isLt
  have valuesDiffer : row.val ≠ following.val := fun eq => different (Fin.ext eq)
  apply Fin.ext
  change row.val = (following.val + 1) % 2
  omega

private theorem other_ne (following : Fin 2) : following + 1 ≠ following := by
  intro eq
  have bound := following.isLt
  have values := congrArg Fin.val eq
  change (following.val + 1) % 2 = following.val at values
  omega

def core {block : ℕ} {Item : Type*} (embed : Cycle block ↪ Item)
    (hole : Cycle block) (following row : Fin 2) : Finset Item :=
  (if row = following then arc (hole + 1) block
    else arc (hole + (block : Cycle block) + 1) block).map embed

/-- The moving row receives the old hole before the move and the new hole
after it; the unchanged row gets the same outer item at both ends. -/
theorem move_completion {block : ℕ} {Item : Type*} [DecidableEq Item]
    (embed : Cycle block ↪ Item) (hole : Cycle block) (following : Fin 2) (outer : Item) :
    complete (core embed hole following) (embed hole) outer following =
      complete (core embed (hole + (block : Cycle block)) (following + 1))
        (embed (hole + (block : Cycle block))) outer following := by
  funext row
  by_cases moving : row = following
  · subst row
    have wrap : hole + (block : Cycle block) + (block : Cycle block) + 1 = hole :=
      (congrArg (fun value : Cycle block => value + 1) (two_moves block hole)).trans
        (sub_add_cancel hole 1)
    have sameArc : insert hole (arc (hole + 1) block) =
        insert (hole + (block : Cycle block)) (arc hole block) :=
      (arc_first hole block).symm.trans (arc_last hole block)
    simpa [complete, core, (other_ne following).symm, wrap, Finset.map_insert] using
      congrArg (Finset.map embed) sameArc
  · have stationary := eq_other moving
    simp only [complete, core, ite_eq_right moving, ite_eq_left stationary]

def completionAt {block : ℕ} {Item : Type*} [DecidableEq Item]
    (embed : Cycle block ↪ Item) (start : Cycle block) (first : Fin 2)
    (step : ℕ) (outer : Item) (holeRow : Fin 2) : Fin 2 → Finset Item :=
  complete (core embed (holeAt block step start) (followingAt step first))
    (embed (holeAt block step start)) outer holeRow

/-- At each move the old and new stock each have a completion shared by the
two consecutive cliques. Within either clique, both stocks and both choices
of hole position are pairwise one-close. -/
theorem even_translation_step {block : ℕ} {Item : Type*} [DecidableEq Item]
    (embed : Cycle block ↪ Item) (start : Cycle block) (first : Fin 2) (step : ℕ) :
    (∀ outer, completionAt embed start first step outer (followingAt step first) =
      completionAt embed start first (step + 1) outer (followingAt step first)) ∧
    (∀ oldOuter newOuter left right, OneClose
      (completionAt embed start first step oldOuter left)
      (completionAt embed start first step newOuter right)) := by
  constructor
  · intro outer
    unfold completionAt
    rw [holeAt_succ, followingAt_succ]
    exact move_completion embed _ _ outer
  · intro oldOuter newOuter left right
    exact completion_clique _ _ oldOuter newOuter left right


end FairDivision.BF.Addendum.FourAgentStockTransport
