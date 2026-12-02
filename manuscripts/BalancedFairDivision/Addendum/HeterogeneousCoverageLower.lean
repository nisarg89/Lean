import BalancedFairDivision.Addendum.Definitions
import FairDivision.Query.ValueOracleCoverage

/-! Deterministic coverage lower bound for heterogeneous value queries. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.BF.Addendum.HeterogeneousCoverage

export FairDivision.Query.ValueOracle (Valuation Query ValueProgram NormalizedMonotone covered
  mem_covered card_covered_le seen mem_seen bundle_owner card_coverage_of_pairwise
  ValueProgram.run ValueProgram.run_eq_of_agree)

noncomputable def thresholdOracle {n m : ℕ} (q : ℕ) (marks : Fin n → Finset (Fin m)) :
    Valuation n m := by
  classical
  exact fun agent items => if q < items.card ∨ ¬ Disjoint items (marks agent) then 1 else 0

noncomputable def baseline {n m : ℕ} (q : ℕ) : Valuation n m :=
  thresholdOracle q fun _ => ∅

theorem thresholdOracle_normalizedMonotone {n m : ℕ} (q : ℕ)
    (marks : Fin n → Finset (Fin m)) : NormalizedMonotone (thresholdOracle q marks) := by
  classical
  intro agent
  refine ⟨by simp [thresholdOracle], ?_⟩
  intro small large hsub
  have himp : (q < small.card ∨ ¬ Disjoint small (marks agent)) →
      (q < large.card ∨ ¬ Disjoint large (marks agent)) := by
    rintro (hcard | hmark)
    · exact Or.inl (hcard.trans_le (Finset.card_le_card hsub))
    · exact Or.inr fun hdis => hmark (Finset.disjoint_of_subset_left hsub hdis)
  simp only [thresholdOracle]
  split_ifs with hsmall hlarge hlarge <;> first | exact (hlarge (himp hsmall)).elim | norm_num

private theorem balanced_card {n q : ℕ} (hn : 0 < n)
    {A : Allocation n (n * q)} (h : IsBalanced A) (agent : Fin n) :
    (bundle A agent).card = q := by
  simpa [upperSize, Nat.mul_div_cancel_left q hn] using h agent

theorem heterogeneous_coverage_lower {n q k : ℕ} (hn : 2 ≤ n) (_hk : 1 ≤ k) (_hkq : k < q)
    (program : ValueProgram n (n * q) (Allocation n (n * q)))
    (correct : ∀ v, NormalizedMonotone v →
      IsBalanced (program.run v).1 ∧ IsEFkk k v (program.run v).1) :
    n * (n - 1) * (q - k) ≤ q * (program.run (baseline q)).2.length := by
  classical
  let result := program.run (baseline q)
  let coverage := covered q result.2
  have hcard := balanced_card (by omega : 0 < n)
    (correct (baseline q) (thresholdOracle_normalizedMonotone q fun _ => ∅)).1
  apply le_trans _ (card_covered_le q result.2)
  apply card_coverage_of_pairwise result.1 coverage
  intro observer owner different
  by_contra! few
  let marks := bundle result.1 owner \ seen coverage observer
  have marksLarge : k < marks.card := by
    dsimp [marks]
    rw [Finset.card_sdiff, hcard owner, Finset.inter_comm]
    omega
  let marked (agent : Fin n) := if agent = observer then marks else ∅
  let adversary := thresholdOracle q marked
  have sameRun : program.run adversary = result := by
    apply ValueProgram.run_eq_of_agree
    rintro ⟨agent, items⟩ hquery
    by_cases hsize : q < items.card
    · simp [adversary, baseline, thresholdOracle, hsize]
    · by_cases same : agent = observer
      · subst agent
        have misses : Disjoint items marks := by
          refine Finset.disjoint_left.mpr ?_
          intro item hitem hmark
          exact (Finset.mem_sdiff.mp hmark).2 (mem_seen.mpr
            (mem_covered.mpr ⟨items, hquery, Nat.le_of_not_gt hsize, hitem⟩))
        simp [adversary, baseline, thresholdOracle, hsize, marked, misses]
      · simp [adversary, baseline, thresholdOracle, hsize, marked, same]
  have fair := (correct adversary (thresholdOracle_normalizedMonotone q marked)).2
  rw [sameRun] at fair
  obtain ⟨ownDeletion, otherDeletion, _, otherBudget, comparison⟩ := fair observer owner
  have ownMisses : Disjoint (bundle result.1 observer \ ownDeletion) marks := by
    refine Finset.disjoint_left.mpr ?_
    intro item hown hmark
    exact different ((bundle_owner (Finset.mem_sdiff.mp hown).1).symm.trans
      (bundle_owner (Finset.mem_sdiff.mp hmark).1))
  have ownSmall : ¬ q < (bundle result.1 observer \ ownDeletion).card := by
    apply Nat.not_lt.mpr
    exact (Finset.card_le_card Finset.sdiff_subset).trans (hcard observer).le
  have otherHits : ¬ Disjoint (bundle result.1 owner \ otherDeletion) marks := by
    intro hdis
    have hsub : marks ⊆ otherDeletion := by
      intro item hmark
      by_contra hnot
      exact Finset.disjoint_left.mp hdis
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hmark).1, hnot⟩) hmark
    exact (marksLarge.not_ge ((Finset.card_le_card hsub).trans otherBudget.2))
  norm_num [adversary, thresholdOracle, marked, otherHits, ownMisses, ownSmall] at comparison

end FairDivision.BF.Addendum.HeterogeneousCoverage
