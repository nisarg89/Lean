import FairDivision.Computation.Optimization.Prices.PriceClipExtrema

/-!
# Deleting an extreme price through signed prefix maxima

These identities replace a separate sorted signed-price list. They
work for any nonempty finite bundle and remain valid when a private
zero is adjoined to a short bundle.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

private theorem price_sum_eq_clipped_sub
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) :
    (∑ x ∈ X, u x) =
      (∑ x ∈ X, max (u x) 0) -
        (∑ x ∈ X, max (-u x) 0) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact (max_zero_sub_eq_self (u x)).symm

private theorem prefix_full_eq_clipped_sum
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) :
    finitePrefixBest u X X.card = ∑ x ∈ X, max (u x) 0 := by
  rw [finitePrefixBest_eq_clipped]
  exact finitePrefixBest_eq_sum_of_card_le
    (fun x => max (u x) 0) X
    (fun x _ => le_max_right _ _) X.card le_rfl

private theorem prefix_pred_eq_clipped_sum_sub_inf
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty) :
    finitePrefixBest u X (X.card - 1) =
      (∑ x ∈ X, max (u x) 0) -
        X.inf' hX (fun x => max (u x) 0) := by
  rw [finitePrefixBest_eq_clipped]
  exact finitePrefixBest_card_pred_eq_sum_sub_inf
    (fun x => max (u x) 0) X hX
    (fun x _ => le_max_right _ _)

private theorem prefix_one_eq_clipped_sup
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty) :
    finitePrefixBest u X 1 =
      X.sup' hX (fun x => max (u x) 0) := by
  rw [finitePrefixBest_eq_clipped]
  exact finitePrefixBest_one_eq_sup
    (fun x => max (u x) 0) X hX
    (fun x _ => le_max_right _ _)

/-- The sum after deleting the largest signed price is a difference
of positive and negative prefix maxima. -/
theorem sum_sub_sup_eq_signedPrefixes
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty) :
    (∑ x ∈ X, u x) - X.sup' hX u =
      finitePrefixBest u X X.card -
        finitePrefixBest u X 1 -
        finitePrefixBest (fun x => -u x) X (X.card - 1) := by
  rw [prefix_full_eq_clipped_sum,
    prefix_one_eq_clipped_sup u X hX,
    prefix_pred_eq_clipped_sum_sub_inf (fun x => -u x) X hX,
    price_sum_eq_clipped_sub u X,
    finset_sup_eq_clip_sup_sub_neg_inf u X hX]
  ring

/-- The sum after deleting the smallest signed price is the dual
difference of positive and negative prefix maxima. -/
theorem sum_sub_inf_eq_signedPrefixes
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty) :
    (∑ x ∈ X, u x) - X.inf' hX u =
      finitePrefixBest u X (X.card - 1) -
        finitePrefixBest (fun x => -u x) X X.card +
        finitePrefixBest (fun x => -u x) X 1 := by
  rw [prefix_pred_eq_clipped_sum_sub_inf u X hX,
    prefix_full_eq_clipped_sum (fun x => -u x) X,
    prefix_one_eq_clipped_sup (fun x => -u x) X hX,
    price_sum_eq_clipped_sub u X,
    finset_inf_eq_clip_inf_sub_neg_sup u X hX]
  ring

end FairDivision.Optimization
