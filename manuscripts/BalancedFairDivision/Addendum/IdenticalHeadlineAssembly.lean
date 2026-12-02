import BalancedFairDivision.Addendum.IdenticalItemsMatroidUnion

/-! Matroid-union assembly for `thm:items-identical` (TeX proof, final rounding step).
If every test set satisfies the rank-cover inequality for a family of rank-`rank`
matroids on a ground set of size `card Agent * rank`, the union theorem gives an
independent partition, and each part has exactly `rank` elements. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.IdenticalHeadlineAssembly

open IdenticalItemsMatroidUnion Matroid

variable {Agent Item : Type*} [Fintype Agent] [DecidableEq Item]

/-- Assembly: a rank-cover family with full rank `rank` and ground size
`card Agent * rank` yields a partition into independent sets, each of size exactly
`rank`. -/
theorem exists_balanced_independentPartition (matroid : Agent → Matroid Item)
    (items : Finset Item) (rank : ℕ)
    (groundCard : items.card = Fintype.card Agent * rank)
    (fullRank : ∀ agent, (matroid agent).eRk (items : Set Item) = (rank : ℕ∞))
    (rankCover : ∀ test ⊆ items, test.card ≤ ∑ agent, subsetRank (matroid agent) test) :
    ∃ part : Agent → Finset Item, IndependentPartition matroid items part ∧
      ∀ agent, (part agent).card = rank := by
  obtain ⟨part, hpart⟩ := (exists_independentPartition_iff_rank_cover matroid items).2 rankCover
  refine ⟨part, hpart, fun agent => ?_⟩
  have hle : ∀ a, (part a).card ≤ rank := by
    intro a
    have hsub : part a ⊆ items := by
      rw [← hpart.cover]
      exact fun _ hmem => Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hmem⟩
    have hencard := (hpart.indep a).encard_le_eRk_of_subset (Finset.coe_subset.mpr hsub)
    rw [Set.encard_coe_eq_coe_finsetCard, fullRank a] at hencard
    exact_mod_cast hencard
  have hsum : ∑ a, (part a).card = items.card := by
    rw [← hpart.cover, Finset.card_biUnion]
    intro a _ b _ hab
    exact hpart.disjoint (Finset.mem_coe.mpr (Finset.mem_univ a))
      (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
  have hall : ∑ a, (part a).card = ∑ _a : Agent, rank := by
    rw [hsum, groundCard, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  exact ((Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).mp hall) agent (Finset.mem_univ agent)


end FairDivision.BF.Addendum.IdenticalHeadlineAssembly
