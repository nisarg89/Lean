import BalancedFairDivision.Addendum.SmallThreeGridRows

/-! A supported lattice vertex is determined by one integer choice per split row. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeGridChoices

open FairDivision.Topology
open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open SmallThreeGridModel SmallThreeGridRows
open scoped BigOperators Classical

def gridChoice {m : ℕ} {x : slice 3} (R : RowCoordinates x)
    (k : GridVertex m) (s : Fin 3) : Fin (m + 1) :=
  if R.first s = R.last s then 0 else k.val (s, R.first s)

def sourceChoice (m : ℕ) {x : slice 3} (R : RowCoordinates x) (s : Fin 3) : ℝ :=
  if R.first s = R.last s then 0 else scaled m x (s, R.first s)

private def rawRows {m : ℕ} {x : slice 3} (R : RowCoordinates x)
    (choices : Fin 3 → Fin (m + 1)) (a : Vertex 3) : Fin (m + 1) :=
  if a.2 = R.first a.1 then
    if R.first a.1 = R.last a.1 then Fin.last m else choices a.1
  else if a.2 = R.last a.1 then
    ⟨m - (choices a.1).val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  else 0

private theorem rawRows_supported {m : ℕ} {x : slice 3} (R : RowCoordinates x)
    (choices : Fin 3 → Fin (m + 1)) :
    gridSupport (rawRows R choices) ⊆ finiteSimplexSupport x.val := by
  rintro ⟨s, c⟩ member
  apply (R.supported s c).mpr
  by_contra! neither
  have nonzero := (Finset.mem_filter.mp member).2
  exact nonzero (by simp [rawRows, neither.1, neither.2])

private theorem sum_two_of_supported {S : Type*} [Fintype S] [DecidableEq S]
    {M : Type*} [AddCommMonoid M] (p q : S) (different : p ≠ q) (f : S → M)
    (support : ∀ s, s ≠ p → s ≠ q → f s = 0) : ∑ s, f s = f p + f q := by
  calc
    _ = ∑ s ∈ ({p, q} : Finset S), f s := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      exact support s hs.1 hs.2
    _ = _ := Finset.sum_pair different

noncomputable def gridFromChoices {m : ℕ} {x : slice 3} (R : RowCoordinates x)
    (choices : Fin 3 → Fin (m + 1)) : GridVertex m := by
  refine ⟨rawRows R choices, ?_, ?_⟩
  · intro s
    by_cases same : R.first s = R.last s
    · calc
        (∑ c : Slot 3, (rawRows R choices (s, c)).val) = (rawRows R choices (s, R.first s)).val := by
          apply Finset.sum_eq_single (R.first s)
          · intro c _ h
            have notLast : c ≠ R.last s := by rwa [← same]
            simp [rawRows, h, notLast]
          · simp
        _ = m := by simp [rawRows, same]
    · rw [sum_two_of_supported (R.first s) (R.last s) same
        (fun c => (rawRows R choices (s, c)).val) (fun c first last => by simp [rawRows, first, last])]
      simp only [rawRows, same, Ne.symm same, ite_true, ite_false, eq_self, Fin.val_mk]
      have bound : (choices s).val ≤ m := Nat.le_of_lt_succ (choices s).isLt
      omega
  · have allowed : Allowed (finiteSimplexSupport x.val) := x.property.1
    exact allowed.mono (rawRows_supported R choices)

theorem gridFromChoices_supported {m : ℕ} {x : slice 3} (R : RowCoordinates x)
    (choices : Fin 3 → Fin (m + 1)) :
    gridSupport (gridFromChoices R choices).val ⊆ finiteSimplexSupport x.val :=
  rawRows_supported R choices

theorem gridFromChoices_choice {m : ℕ} {x : slice 3} (R : RowCoordinates x)
    (choices : Fin 3 → Fin (m + 1)) (s : Fin 3) :
    gridChoice R (gridFromChoices R choices) s =
      if R.first s = R.last s then 0 else choices s := by
  change (if R.first s = R.last s then 0 else rawRows R choices (s, R.first s)) = _
  by_cases same : R.first s = R.last s <;> simp [rawRows, same]

theorem gridValue_zero_outside {m : ℕ} {x : slice 3} (R : RowCoordinates x) {k : GridVertex m}
    (support : gridSupport k.val ⊆ finiteSimplexSupport x.val) {s c}
    (first : c ≠ R.first s) (last : c ≠ R.last s) : (k.val (s, c)).val = 0 := by
  by_contra nonzero
  have present : (s, c) ∈ gridSupport k.val :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonzero⟩
  exact ((R.supported s c).mp (support present)).elim first last

theorem gridFromChoices_roundtrip {m : ℕ} {x : slice 3} (R : RowCoordinates x) (k : GridVertex m)
    (support : gridSupport k.val ⊆ finiteSimplexSupport x.val) :
    gridFromChoices R (gridChoice R k) = k := by
  apply Subtype.ext
  funext a
  rcases a with ⟨s, c⟩
  apply Fin.ext
  change (rawRows R (gridChoice R k) (s, c)).val = (k.val (s, c)).val
  by_cases same : R.first s = R.last s
  · have firstMass : (k.val (s, R.first s)).val = m := by
      calc
        _ = ∑ c : Slot 3, (k.val (s, c)).val := by
          symm
          apply Finset.sum_eq_single (R.first s)
          · intro other _ different
            exact gridValue_zero_outside R support different (by rwa [← same])
          · simp
        _ = m := k.property.1 s
    by_cases atFirst : c = R.first s
    · subst c
      have rawMass : (rawRows R (gridChoice R k) (s, R.first s)).val = m := by
        simp [rawRows, same]
      exact rawMass.trans firstMass.symm
    · have atLast : c ≠ R.last s := by rwa [← same]
      simp [rawRows, atFirst, atLast, gridValue_zero_outside R support atFirst atLast]
  · by_cases atFirst : c = R.first s
    · simp [rawRows, gridChoice, atFirst, same]
    · by_cases atLast : c = R.last s
      · have total : (k.val (s, R.first s)).val + (k.val (s, R.last s)).val = m := by
          simpa only [sum_two_of_supported (R.first s) (R.last s) same
            (fun c => (k.val (s, c)).val) (fun _ => gridValue_zero_outside R support)] using
              k.property.1 s
        simp [rawRows, atLast, gridChoice, same, Ne.symm same]
        omega
      · simp [rawRows, atFirst, atLast, gridValue_zero_outside R support atFirst atLast]


end FairDivision.BF.Addendum.SmallThreeGridChoices
