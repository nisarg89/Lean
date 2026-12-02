import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

namespace FairDivision.BF.Addendum.PoolSlotPacking

open Finset
open scoped BigOperators

variable {n m : ℕ}

/-- Each column is a half-open interval of item indices in `[0, m)`. -/
structure Configuration (m : ℕ) (minimum : Fin n → ℕ) where
  left : Fin n → ℕ
  right : Fin n → ℕ
  length_le : ∀ column, left column + minimum column ≤ right column
  right_le : ∀ column, right column ≤ m
  ordered : ∀ {before after}, before < after → left before < right before →
    left after < right after → right before ≤ left after

variable {minimum : Fin n → ℕ}

/-- Inclusion in each column, treating every zero-length interval as empty. -/
def Included (source target : Configuration m minimum) : Prop :=
  ∀ column, source.left column = source.right column ∨
    (target.left column ≤ source.left column ∧ source.right column ≤ target.right column)

instance : Preorder (Configuration m minimum) where
  le := Included
  le_refl _ _ := Or.inr ⟨le_rfl, le_rfl⟩
  le_trans source middle target first second column := by
    rcases first column with empty | ⟨left₁, right₁⟩
    · exact Or.inl empty
    rcases second column with empty | ⟨left₂, right₂⟩
    · have valid := source.length_le column
      exact Or.inl (by omega)
    · exact Or.inr ⟨left₂.trans left₁, right₁.trans right₂⟩

def prefixLength (minimum : Fin n → ℕ) (count : ℕ) : ℕ :=
  ∑ index ∈ range count, if inside : index < n then minimum ⟨index, inside⟩ else 0

theorem prefix_succ (column : Fin n) :
    prefixLength minimum (column.val + 1) = prefixLength minimum column.val + minimum column := by
  simp [prefixLength, Finset.sum_range_succ, column.isLt]

theorem prefix_mono : Monotone (prefixLength minimum) := by
  intro start stop h
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- An already processed positive column has both endpoints fixed by the minima. -/
def PackedBefore (config : Configuration m minimum) (count : ℕ) : Prop :=
  ∀ column, column.val < count → 0 < minimum column →
    config.left column = prefixLength minimum column.val ∧
      config.right column = prefixLength minimum (column.val + 1)

def packed (capacity : prefixLength minimum n ≤ m) : Configuration m minimum where
  left column := prefixLength minimum column.val
  right column := prefixLength minimum (column.val + 1)
  length_le column := (prefix_succ column).ge
  right_le column := (prefix_mono (Nat.succ_le_of_lt column.isLt)).trans capacity
  ordered order _ _ := prefix_mono (Nat.succ_le_of_lt order)

theorem prefixLength_full : prefixLength minimum n = ∑ column : Fin n, minimum column :=
  (Finset.sum_fin_eq_sum_range minimum).symm

def deleteZero (config : Configuration m minimum) : Configuration m minimum where
  left column := if minimum column = 0 then 0 else config.left column
  right column := if minimum column = 0 then 0 else config.right column
  length_le column := by
    by_cases zero : minimum column = 0
    · simp [zero]
    · simpa [zero] using config.length_le column
  right_le column := by
    split
    · exact Nat.zero_le _
    · exact config.right_le column
  ordered {earlier later} order earlierNonempty laterNonempty := by
    by_cases earlierZero : minimum earlier = 0
    · simp [earlierZero] at earlierNonempty
    by_cases laterZero : minimum later = 0
    · simp [laterZero] at laterNonempty
    simpa [earlierZero, laterZero] using config.ordered order
      (by simpa [earlierZero] using earlierNonempty)
      (by simpa [laterZero] using laterNonempty)

theorem deleteZero_le (config : Configuration m minimum) : deleteZero config ≤ config := by
  intro column
  by_cases zero : minimum column = 0
  · exact Or.inl (by simp [deleteZero, zero])
  · exact Or.inr (by simp [deleteZero, zero])

theorem deleteZero_mono : Monotone (deleteZero (m := m) (minimum := minimum)) := by
  intro source target included column
  by_cases zero : minimum column = 0
  · exact Or.inl (by simp [deleteZero, zero])
  · simpa [deleteZero, zero] using included column

def ZeroDeleted (config : Configuration m minimum) : Prop :=
  ∀ column, minimum column = 0 → config.left column = config.right column

theorem deleteZero_zeroDeleted (config : Configuration m minimum) :
    ZeroDeleted (deleteZero config) := by
  intro column zero
  simp [deleteZero, zero]

private theorem prefix_le_left (config : Configuration m minimum) (column : Fin n)
    (positive : 0 < minimum column) (fixed : PackedBefore config column.val) :
    prefixLength minimum column.val ≤ config.left column := by
  have bounded : ∀ count ≤ column.val, prefixLength minimum count ≤ config.left column := by
    intro count
    induction count with
    | zero => simp [prefixLength]
    | succ count ih =>
      intro bound
      have earlier : count < column.val := by omega
      let previous : Fin n := ⟨count, earlier.trans column.isLt⟩
      have step := prefix_succ (minimum := minimum) previous
      change prefixLength minimum (count + 1) = prefixLength minimum count + minimum previous at step
      by_cases previousPositive : 0 < minimum previous
      · rw [← (fixed previous earlier previousPositive).2]
        exact config.ordered earlier (by have := config.length_le previous; omega)
          (by have := config.length_le column; omega)
      · have previousBound := ih (Nat.le_of_lt earlier)
        omega
  exact bounded _ le_rfl

private def move (config : Configuration m minimum) (column : Fin n)
    (positive : 0 < minimum column) (fixed : PackedBefore config column.val)
    (deleted : ZeroDeleted config) (endpoint : ℕ)
    (enough : prefixLength minimum column.val + minimum column ≤ endpoint)
    (within : endpoint ≤ config.right column) : Configuration m minimum where
  left index := if index = column then prefixLength minimum column.val else config.left index
  right index := if index = column then endpoint else config.right index
  length_le index := by
    by_cases same : index = column
    · subst index
      simpa using enough
    · simpa [same] using config.length_le index
  right_le index := by
    split
    · exact within.trans (config.right_le column)
    · exact config.right_le index
  ordered {earlier later} order earlierNonempty laterNonempty := by
    have oldNonempty : config.left column < config.right column := by
      have := config.length_le column
      omega
    by_cases earlierSame : earlier = column
    · subst earlier
      have laterDifferent : later ≠ column := ne_of_gt order
      simp only [ite_eq_right laterDifferent] at laterNonempty ⊢
      exact within.trans (config.ordered order oldNonempty laterNonempty)
    by_cases laterSame : later = column
    · subst later
      simp only [ite_eq_right earlierSame] at earlierNonempty ⊢
      have earlierPositive : 0 < minimum earlier := by
        by_cases zero : minimum earlier = 0
        · exact ((Nat.ne_of_lt earlierNonempty) (deleted earlier zero)).elim
        · omega
      rw [(fixed earlier order earlierPositive).2]
      exact prefix_mono (Nat.succ_le_of_lt order)
    · simp only [ite_eq_right earlierSame, ite_eq_right laterSame] at earlierNonempty laterNonempty ⊢
      exact config.ordered order earlierNonempty laterNonempty

def extend (config : Configuration m minimum) (column : Fin n)
    (positive : 0 < minimum column) (fixed : PackedBefore config column.val)
    (deleted : ZeroDeleted config) : Configuration m minimum :=
  move config column positive fixed deleted (config.right column)
    ((Nat.add_le_add_right (prefix_le_left config column positive fixed) _).trans
      (config.length_le column)) le_rfl

def shorten (config : Configuration m minimum) (column : Fin n)
    (positive : 0 < minimum column) (fixed : PackedBefore config column.val)
    (deleted : ZeroDeleted config) : Configuration m minimum :=
  move config column positive fixed deleted (prefixLength minimum column.val + minimum column) le_rfl
    ((Nat.add_le_add_right (prefix_le_left config column positive fixed) _).trans
      (config.length_le column))

theorem le_extend (config : Configuration m minimum) (column : Fin n)
    (positive : 0 < minimum column) (fixed : PackedBefore config column.val)
    (deleted : ZeroDeleted config) : config ≤ extend config column positive fixed deleted := by
  intro index
  by_cases same : index = column
  · subst index
    exact Or.inr (by simpa [extend, move] using prefix_le_left config column positive fixed)
  · exact Or.inr (by simp [extend, move, same])

theorem shorten_le_extend (config : Configuration m minimum) (column : Fin n)
    (positive : 0 < minimum column) (fixed : PackedBefore config column.val)
    (deleted : ZeroDeleted config) :
    shorten config column positive fixed deleted ≤ extend config column positive fixed deleted := by
  intro index
  by_cases same : index = column
  · subst index
    exact Or.inr (by
      simpa [shorten, extend, move] using
        (Nat.add_le_add_right (prefix_le_left config column positive fixed) _).trans
          (config.length_le column))
  · exact Or.inr (by simp [shorten, extend, move, same])

theorem extend_mono {source target : Configuration m minimum} (included : source ≤ target)
    (column : Fin n) (positive : 0 < minimum column)
    (sourceFixed : PackedBefore source column.val) (targetFixed : PackedBefore target column.val)
    (sourceDeleted : ZeroDeleted source) (targetDeleted : ZeroDeleted target) :
    extend source column positive sourceFixed sourceDeleted ≤
      extend target column positive targetFixed targetDeleted := by
  intro index
  by_cases same : index = column
  · subst index
    rcases included column with empty | endpoints
    · have := source.length_le column
      omega
    · exact Or.inr (by simpa [extend, move] using endpoints.2)
  · simpa [extend, move, same] using included index

theorem shorten_mono {source target : Configuration m minimum} (included : source ≤ target)
    (column : Fin n) (positive : 0 < minimum column)
    (sourceFixed : PackedBefore source column.val) (targetFixed : PackedBefore target column.val)
    (sourceDeleted : ZeroDeleted source) (targetDeleted : ZeroDeleted target) :
    shorten source column positive sourceFixed sourceDeleted ≤
      shorten target column positive targetFixed targetDeleted := by
  intro index
  by_cases same : index = column
  · subst index
    exact Or.inr (by simp [shorten, move])
  · simpa [shorten, move, same] using included index

theorem shorten_packedBefore (config : Configuration m minimum) (column : Fin n)
    (positive : 0 < minimum column) (fixed : PackedBefore config column.val)
    (deleted : ZeroDeleted config) :
    PackedBefore (shorten config column positive fixed deleted) (column.val + 1) := by
  intro index bound indexPositive
  by_cases same : index = column
  · subst index
    simp [shorten, move, prefix_succ column]
  · have different : index.val ≠ column.val := fun equal => same (Fin.ext equal)
    simpa [shorten, move, same] using fixed index (by omega) indexPositive

theorem shorten_zeroDeleted (config : Configuration m minimum) (column : Fin n)
    (positive : 0 < minimum column) (fixed : PackedBefore config column.val)
    (deleted : ZeroDeleted config) : ZeroDeleted (shorten config column positive fixed deleted) := by
  intro index zero
  have different : index ≠ column := by
    rintro rfl
    omega
  simpa [shorten, move, different] using deleted index zero

/-- A stage of the greedy pass after removing all zero-minimum columns. -/
abbrev Stage (m : ℕ) (minimum : Fin n → ℕ) (count : ℕ) :=
  {config : Configuration m minimum // PackedBefore config count ∧ ZeroDeleted config}

def initial : Configuration m minimum →o Stage m minimum 0 where
  toFun config := ⟨deleteZero config, fun _ earlier => (Nat.not_lt_zero _ earlier).elim,
    deleteZero_zeroDeleted config⟩
  monotone' := deleteZero_mono

/-- The two monotone maps for a column, with identity steps at zero minima. -/
theorem greedy_step (column : Fin n) :
    ∃ extendStep : Stage m minimum column.val →o Configuration m minimum,
      ∃ shortenStep : Stage m minimum column.val →o Stage m minimum (column.val + 1),
        ∀ config, config.val ≤ extendStep config ∧ (shortenStep config).val ≤ extendStep config := by
  by_cases positive : 0 < minimum column
  · refine ⟨⟨fun config => extend config.val column positive config.property.1 config.property.2,
        fun source target included => extend_mono included column positive source.property.1
          target.property.1 source.property.2 target.property.2⟩, ?_⟩
    refine ⟨⟨fun config => ⟨shorten config.val column positive config.property.1 config.property.2,
          shorten_packedBefore config.val column positive config.property.1 config.property.2,
          shorten_zeroDeleted config.val column positive config.property.1 config.property.2⟩,
        fun source target included => shorten_mono included column positive source.property.1
          target.property.1 source.property.2 target.property.2⟩, ?_⟩
    intro config
    exact ⟨le_extend config.val column positive config.property.1 config.property.2,
      shorten_le_extend config.val column positive config.property.1 config.property.2⟩
  · have advance (config : Stage m minimum column.val) : PackedBefore config.val (column.val + 1) := by
      intro index bound indexPositive
      apply config.property.1 index _ indexPositive
      have different : index.val ≠ column.val := by
        intro equal
        exact positive (Fin.ext equal ▸ indexPositive)
      omega
    exact ⟨⟨Subtype.val, fun _ _ included => included⟩,
      ⟨fun config => ⟨config.val, advance config, config.property.2⟩, fun _ _ included => included⟩,
      fun _ => ⟨le_rfl, le_rfl⟩⟩

theorem exists_packed (capacity : (∑ column : Fin n, minimum column) ≤ m) :
    Nonempty (Stage m minimum n) := by
  refine ⟨⟨packed (prefixLength_full.trans_le capacity), fun _ _ _ => ⟨rfl, rfl⟩, ?_⟩⟩
  intro column zero
  simp [packed, prefix_succ column, zero]

theorem packed_endpoint (capacity : prefixLength minimum n ≤ m) (config : Stage m minimum n) :
    config.val ≤ packed capacity ∧ packed capacity ≤ config.val := by
  have comparisons (column : Fin n) :
      (config.val.left column = config.val.right column ∨
        ((packed capacity).left column ≤ config.val.left column ∧
          config.val.right column ≤ (packed capacity).right column)) ∧
      ((packed capacity).left column = (packed capacity).right column ∨
        (config.val.left column ≤ (packed capacity).left column ∧
          (packed capacity).right column ≤ config.val.right column)) := by
    by_cases zero : minimum column = 0
    · exact ⟨Or.inl (config.property.2 column zero),
        Or.inl (by simp [packed, prefix_succ column, zero])⟩
    · obtain ⟨left, right⟩ := config.property.1 column column.isLt (by omega)
      exact ⟨Or.inr ⟨left.ge, right.le⟩, Or.inr ⟨left.le, right.ge⟩⟩
  exact ⟨fun column => (comparisons column).1, fun column => (comparisons column).2⟩


end FairDivision.BF.Addendum.PoolSlotPacking
