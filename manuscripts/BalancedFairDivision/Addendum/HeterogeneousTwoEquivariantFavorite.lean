import BalancedFairDivision.Addendum.HeterogeneousTwoAssembly

/-! Observer-and-position relabel equivariance of the items-two score threshold. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.HeterogeneousTwoEquivariantFavorite

open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open FairDivision.BF.Addendum.HeterogeneousTwoExistence
open FairDivision.BF.Addendum.HeterogeneousTwoAssembly

theorem overlap_relabel {n m : ℕ} (perm : Equiv.Perm (Fin n)) (weight : Weights n)
    (position : Fin n) :
    overlap (m := m) (relabel perm weight) (perm position) = overlap weight position := by
  have columnSum (slot : Slot n) :
      ∑ label, (relabel perm weight).val (label, slot) = ∑ label, weight.val (label, slot) :=
    Equiv.sum_comp perm.symm (fun label => weight.val (label, slot))
  have prefixEq (stop : ℕ) :
      slotPrefix m (relabel perm weight) stop = slotPrefix m weight stop := by
    unfold slotPrefix
    simp only [columnSum]
  funext item
  simp only [overlap, prefixEq, relabel_apply]

theorem itemsTwoScoreThreshold_relabel_observer {n m : ℕ} (perm : Equiv.Perm (Fin n))
    {weight : Weights n} (hslice : weight ∈ slice n) (hm : n ≤ m)
    (valuation : Fin n → Finset (Fin m) → ℝ) (observer position : Fin n) :
    itemsTwoScoreThreshold (relabel perm weight) (relabel_mem_slice perm hslice) hm
        (fun agent => valuation (perm.symm agent)) (perm observer) (perm position) =
      itemsTwoScoreThreshold weight hslice hm valuation observer position := by
  have choose_congr_prop : ∀ {P Q : ℝ → Prop} (hp : ∃ t, P t) (hq : ∃ t, Q t),
      P = Q → Classical.choose hp = Classical.choose hq := by
    intro P Q hp hq h
    subst h
    rfl
  unfold itemsTwoScoreThreshold
  refine choose_congr_prop _ _ ?_
  funext threshold
  simp only [overlap_relabel, Equiv.symm_apply_apply]


end FairDivision.BF.Addendum.HeterogeneousTwoEquivariantFavorite
