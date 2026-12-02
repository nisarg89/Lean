import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace FairDivision.BF.Addendum.IdenticalItemsRankCertificate

variable {Item Agent : Type*} [Fintype Item] [Fintype Agent]

/-- The natural-number rank of a finite set, using Mathlib's extended rank. -/
noncomputable def subsetRank (matroid : Matroid Item) (items : Finset Item) : ℕ :=
  (matroid.eRk (items : Set Item)).toNat

/-- A finite convex mixture of base indicators satisfies the subset rank inequality. -/
theorem rowMass_le_subsetRank [DecidableEq Item] {Sample : Type*} (matroid : Matroid Item)
    (samples : Finset Sample) (base : Sample → Finset Item) (weight : Sample → ℝ)
    (row : Item → ℝ) (items : Finset Item)
    (hbase : ∀ sample ∈ samples, matroid.IsBase (base sample : Set Item))
    (hweight : ∀ sample ∈ samples, 0 ≤ weight sample)
    (htotal : ∑ sample ∈ samples, weight sample = 1)
    (hrow : ∀ item, row item = ∑ sample ∈ samples,
      if item ∈ base sample then weight sample else 0) :
    ∑ item ∈ items, row item ≤ (subsetRank matroid items : ℝ) := by
  classical
  simp only [hrow]
  rw [Finset.sum_comm]
  calc
    _ = ∑ sample ∈ samples, ((items ∩ base sample).card : ℝ) * weight sample := by
      apply Finset.sum_congr rfl
      intro sample _
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 2
    _ ≤ ∑ sample ∈ samples, (subsetRank matroid items : ℝ) * weight sample := by
      apply Finset.sum_le_sum
      intro sample hsample
      apply mul_le_mul_of_nonneg_right _ (hweight sample hsample)
      have hrank : (items ∩ base sample : Finset Item).card ≤ subsetRank matroid items := by
        have hindep := (hbase sample hsample).indep.inter_left (items : Set Item)
        have hle := hindep.encard_le_eRk_of_subset Set.inter_subset_left
        have hfinite : matroid.eRk (items : Set Item) ≠ ⊤ :=
          Matroid.eRk_ne_top_iff.mpr (matroid.isRkFinite_of_finite items.finite_toSet)
        rw [← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard,
          ← ENat.natCast_toNat_eq_self.mpr hfinite] at hle
        unfold subsetRank
        exact_mod_cast hle
      exact_mod_cast hrank
    _ = _ := by rw [← Finset.mul_sum, htotal, mul_one]

/-- Column totals of one and row errors strictly below `1 / n` imply every integral
rank-sum inequality needed for the finite matroid partition theorem. -/
theorem card_le_sum_subsetRank [DecidableEq Item] [Nonempty Agent] {Sample : Type*}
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
      1 / (Fintype.card Agent : ℝ)) (items : Finset Item) :
    items.card ≤ ∑ agent, subsetRank (matroid agent) items := by
  classical
  have hcard : (Fintype.card Agent : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Agent).ne'
  have hrow (agent : Agent) :
      ∑ item ∈ items, row agent item <
        (subsetRank (matroid agent) items : ℝ) + 1 / (Fintype.card Agent : ℝ) := by
    have herr : ∑ item ∈ items, (row agent item - approx agent item) <
        1 / (Fintype.card Agent : ℝ) := by
      calc
        _ ≤ ∑ item ∈ items, |row agent item - approx agent item| :=
          Finset.sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ item, |row agent item - approx agent item| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
        _ < _ := herror agent
    rw [Finset.sum_sub_distrib] at herr
    have hmass := rowMass_le_subsetRank (matroid agent) (samples agent) (base agent)
      (weight agent) (approx agent) items (hbase agent) (hweight agent) (htotal agent)
      (happrox agent)
    linarith
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Agent))
    (fun agent _ => hrow agent)
  rw [Finset.sum_comm, Finset.sum_add_distrib] at hsum
  simp only [hcolumns, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hsum
  rw [mul_one_div_cancel hcard, ← Nat.cast_sum, ← Nat.cast_one, ← Nat.cast_add] at hsum
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hsum)


end FairDivision.BF.Addendum.IdenticalItemsRankCertificate
