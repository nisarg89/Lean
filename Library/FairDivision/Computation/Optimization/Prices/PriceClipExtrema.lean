import FairDivision.Computation.Optimization.Prefixes.PrefixCardinalOne

/-!
# Finite extrema of clipped signed prices

The largest positive part is the positive part of the largest price;
the least negative magnitude is the negative part of that same price.
Dual identities hold at the minimum price.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

private theorem finset_sup_clip
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty) :
    X.sup' hX (fun x => max (u x) 0) =
      max (X.sup' hX u) 0 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    exact max_le
      ((Finset.le_sup' u hx).trans (le_max_left _ _))
      (le_max_right _ _)
  · apply max_le
    · apply Finset.sup'_le
      intro x hx
      exact (le_max_left (u x) 0).trans
        (Finset.le_sup' (fun x => max (u x) 0) hx)
    · exact (le_max_right (u hX.choose) 0).trans
        (Finset.le_sup' (fun x => max (u x) 0) hX.choose_spec)

private theorem finset_inf_clip
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty) :
    X.inf' hX (fun x => max (u x) 0) =
      max (X.inf' hX u) 0 := by
  apply le_antisymm
  · obtain ⟨x,hx,heq⟩ := Finset.exists_mem_eq_inf' hX u
    calc
      _ ≤ max (u x) 0 := Finset.inf'_le (fun x => max (u x) 0) hx
      _ = max (X.inf' hX u) 0 := by rw [heq]
  · apply Finset.le_inf'
    intro x hx
    exact max_le
      ((Finset.inf'_le u hx).trans (le_max_left _ _))
      (le_max_right _ _)

private theorem finset_inf_neg
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty) :
    X.inf' hX (fun x => -u x) = -X.sup' hX u := by
  apply le_antisymm
  · obtain ⟨x,hx,heq⟩ := Finset.exists_mem_eq_sup' hX u
    calc
      _ ≤ -u x := Finset.inf'_le (fun x => -u x) hx
      _ = -X.sup' hX u := by rw [heq]
  · apply Finset.le_inf'
    intro x hx
    have hsup := Finset.le_sup' u hx
    linarith

private theorem finset_sup_neg
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty) :
    X.sup' hX (fun x => -u x) = -X.inf' hX u := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    have hinf := Finset.inf'_le u hx
    linarith
  · obtain ⟨x,hx,heq⟩ := Finset.exists_mem_eq_inf' hX u
    calc
      -X.inf' hX u = -u x := by rw [heq]
      _ ≤ X.sup' hX (fun x => -u x) :=
        Finset.le_sup' (fun x => -u x) hx

/-- The largest signed price is the largest positive part minus the
least negative magnitude. -/
theorem finset_sup_eq_clip_sup_sub_neg_inf
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty) :
    X.sup' hX u =
      X.sup' hX (fun x => max (u x) 0) -
        X.inf' hX (fun x => max (-u x) 0) := by
  rw [finset_sup_clip u X hX,
    finset_inf_clip (fun x => -u x) X hX,
    finset_inf_neg u X hX]
  exact (max_zero_sub_eq_self (X.sup' hX u)).symm

/-- The least signed price is the least positive part minus the
largest negative magnitude. -/
theorem finset_inf_eq_clip_inf_sub_neg_sup
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty) :
    X.inf' hX u =
      X.inf' hX (fun x => max (u x) 0) -
        X.sup' hX (fun x => max (-u x) 0) := by
  rw [finset_inf_clip u X hX,
    finset_sup_clip (fun x => -u x) X hX,
    finset_sup_neg u X hX]
  exact (max_zero_sub_eq_self (X.inf' hX u)).symm

end FairDivision.Optimization
