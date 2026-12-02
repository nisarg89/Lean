import BalancedFairDivision.Addendum.IdenticalItemsMatroidUnion
import BalancedFairDivision.Addendum.IdenticalItemsRankCertificate

open scoped BigOperators

namespace FairDivision.BF.Addendum.IdenticalItemsRounding

variable {Agent Item Sample : Type*} [Fintype Agent] [Nonempty Agent]
  [Fintype Item] [DecidableEq Item]

/-- Coordinatewise mixture error below the integral rank gap gives an exact
partition, on the entire ground type (including any distinct dummy copies). -/
theorem exists_independentPartition_of_coordinate_error
    (matroid : Agent → Matroid Item) (samples : Agent → Finset Sample)
    (base : Agent → Sample → Finset Item) (weight : Agent → Sample → ℝ)
    (row approx : Agent → Item → ℝ) (δ : ℝ)
    (hbase : ∀ agent sample, sample ∈ samples agent →
      (matroid agent).IsBase (base agent sample : Set Item))
    (hweight : ∀ agent sample, sample ∈ samples agent → 0 ≤ weight agent sample)
    (htotal : ∀ agent, ∑ sample ∈ samples agent, weight agent sample = 1)
    (happrox : ∀ agent item, approx agent item = ∑ sample ∈ samples agent,
      if item ∈ base agent sample then weight agent sample else 0)
    (hcolumns : ∀ item, ∑ agent, row agent item = 1)
    (herror : ∀ agent item, |row agent item - approx agent item| ≤ δ)
    (hδ : (Fintype.card Item : ℝ) * δ < 1 / (Fintype.card Agent : ℝ)) :
    ∃ part, IdenticalItemsMatroidUnion.IndependentPartition matroid Finset.univ part := by
  apply (IdenticalItemsMatroidUnion.exists_independentPartition_iff_rank_cover matroid Finset.univ).2
  intro items _
  exact IdenticalItemsRankCertificate.card_le_sum_subsetRank matroid samples base weight row approx
    hbase hweight htotal happrox hcolumns (fun agent =>
      (calc
        ∑ item, |row agent item - approx agent item| ≤ ∑ _item : Item, δ :=
          Finset.sum_le_sum (fun item _ => herror agent item)
        _ = (Fintype.card Item : ℝ) * δ := by simp [nsmul_eq_mul]
        _ < _ := hδ)) items

/- The uniform coordinate bound is only a sufficient way to obtain the rank
cover inequalities. The exact hypothesis needed by that certificate is the
per-agent l1 error bound. -/
theorem exists_independentPartition_of_l1_error
    (matroid : Agent → Matroid Item) (samples : Agent → Finset Sample)
    (base : Agent → Sample → Finset Item) (weight : Agent → Sample → ℝ)
    (row approx : Agent → Item → ℝ)
    (hbase : ∀ agent sample, sample ∈ samples agent →
      (matroid agent).IsBase (base agent sample : Set Item))
    (hweight : ∀ agent sample, sample ∈ samples agent → 0 ≤ weight agent sample)
    (htotal : ∀ agent, ∑ sample ∈ samples agent, weight agent sample = 1)
    (happrox : ∀ agent item, approx agent item = ∑ sample ∈ samples agent,
      if item ∈ base agent sample then weight agent sample else 0)
    (hcolumns : ∀ item, ∑ agent, row agent item = 1)
    (herror : ∀ agent, ∑ item, |row agent item - approx agent item| <
      1 / (Fintype.card Agent : ℝ)) :
    ∃ part, IdenticalItemsMatroidUnion.IndependentPartition matroid Finset.univ part := by
  apply (IdenticalItemsMatroidUnion.exists_independentPartition_iff_rank_cover matroid Finset.univ).2
  intro items _
  exact IdenticalItemsRankCertificate.card_le_sum_subsetRank matroid samples base weight row approx
    hbase hweight htotal happrox hcolumns herror items


end FairDivision.BF.Addendum.IdenticalItemsRounding
