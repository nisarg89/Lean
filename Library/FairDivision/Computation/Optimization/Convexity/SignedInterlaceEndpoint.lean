import FairDivision.Computation.Optimization.Prices.PricePrefixIdentities
import FairDivision.Computation.Optimization.Prefixes.PrefixShiftTelescoping
import FairDivision.Computation.Optimization.Prefixes.PrefixZero

/-!
# Extreme-deletion comparison from signed prefix interlacing

Two equally sized nonempty bundles whose positive and negative prefix
increments interlace satisfy the manuscript's cross inequality: the
sum after removing the largest price from the first is at most the sum
after removing the smallest price from the second.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem sum_sub_sup_le_sum_sub_inf_of_signed_interlace
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X Y : Finset α)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hCard : X.card = Y.card)
    (hPos : ∀ k < X.card - 1,
      finitePrefixBest u X (k + 2) -
          finitePrefixBest u X (k + 1) ≤
        finitePrefixBest u Y (k + 1) -
          finitePrefixBest u Y k)
    (hNeg : ∀ k < X.card - 1,
      finitePrefixBest (fun x => -u x) Y (k + 2) -
          finitePrefixBest (fun x => -u x) Y (k + 1) ≤
        finitePrefixBest (fun x => -u x) X (k + 1) -
          finitePrefixBest (fun x => -u x) X k) :
    (∑ x ∈ X, u x) - X.sup' hX u ≤
      (∑ y ∈ Y, u y) - Y.inf' hY u := by
  have hK : 1 ≤ X.card := Finset.card_pos.mpr hX
  have hSucc : X.card - 1 + 1 = X.card := Nat.sub_add_cancel hK
  have hPTel := shifted_prefix_sum_le
    (fun t => finitePrefixBest u X t)
    (fun t => finitePrefixBest u Y t)
    (X.card - 1) hPos
  have hNTel := shifted_prefix_sum_le
    (fun t => finitePrefixBest (fun x => -u x) Y t)
    (fun t => finitePrefixBest (fun x => -u x) X t)
    (X.card - 1) hNeg
  rw [hSucc, finitePrefixBest_zero] at hPTel hNTel
  have hXid := sum_sub_sup_eq_signedPrefixes u X hX
  have hYid := sum_sub_inf_eq_signedPrefixes u Y hY
  rw [← hCard] at hYid
  linarith

end FairDivision.Optimization
