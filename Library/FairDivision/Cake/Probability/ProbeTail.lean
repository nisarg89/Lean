import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.NormNum

/-!
# Burnt probe tails

Fix the cells, so that the bad agents for a cell are those with cost greater
than eight times that cell's mean. `start` is the event that a given batch is
executed. The conditional step law can be supplied on finite history fibers;
no independence between draws or between batches is required.
-/

set_option autoImplicit false
noncomputable section

namespace FairDivision.Cake.ProbeTail

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def allBad (start : Set Ω) (bad : ℕ → Set Ω) (s : Finset ℕ) : Set Ω :=
  {ω | ω ∈ start ∧ ∀ j ∈ s, ω ∈ bad j}

/-- The conditional bad mass inequality on the past events needed by the proof.
The cross-multiplied form also covers histories of mass zero. -/
def QuarterLaw (μ : Measure Ω) (start : Set Ω) (bad : ℕ → Set Ω) (n : ℕ) : Prop :=
  ∀ i < n, ∀ s ⊆ Finset.range i,
    μ (allBad start bad s ∩ bad i) ≤ (4 : ℝ≥0∞)⁻¹ * μ (allBad start bad s)

/-- A superset of the actual failure event when a failed batch has more than `3h` bad draws. -/
def batchFailure (start : Set Ω) (bad : ℕ → Set Ω) (h : ℕ) : Set Ω := by
  classical
  exact {ω | ω ∈ start ∧ 3*h ≤ ((Finset.range (4*h)).filter fun j => ω ∈ bad j).card}

/-- Uniformly drawing from the remaining pool has bad mass at most one quarter
when at most one eighth of the original agents are bad and half are still available. -/
theorem pool_bad_mass_le_quarter {α : Type*} [DecidableEq α]
    (pool bad : Finset α) (k : ℕ) (hk : 0 < k)
    (hbad : 8 * bad.card ≤ k) (hpool : k ≤ 2 * pool.card) :
    ((pool ∩ bad).card : ℝ≥0∞) / (pool.card : ℝ≥0∞) ≤ (4 : ℝ≥0∞)⁻¹ := by
  have hc : (pool ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
  have hn : (pool ∩ bad).card * 4 ≤ pool.card := by omega
  have hp : pool.card ≠ 0 := by omega
  have hp' : (pool.card : ℝ≥0∞) ≠ 0 := by simpa using hp
  apply (ENNReal.div_le_iff hp' (by simp)).2
  rw [mul_comm, ← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by simp : (4 : ℝ≥0∞) ≠ 0))
    (Or.inl (by simp : (4 : ℝ≥0∞) ≠ ∞))).2
  exact_mod_cast hn

/-- A per-next conditional bound on each executed history fiber sums to the
same bound on every event specifying bad draws at selected past positions. -/
theorem quarterLaw_of_prefix_fibers {α : Type*} [Finite α] (μ : Measure Ω)
    (start : Set Ω) (bad : ℕ → Set Ω) (n : ℕ) (history : ℕ → Ω → α)
    (hstart : MeasurableSet start) (hhist : ∀ i a, MeasurableSet {ω | history i ω = a})
    (hprior : ∀ i < n, ∀ j < i, ∀ ω ω', history i ω = history i ω' →
      (ω ∈ bad j ↔ ω' ∈ bad j))
    (hnext : ∀ i < n, ∀ a,
      μ ((start ∩ {ω | history i ω = a}) ∩ bad i) ≤
        (4 : ℝ≥0∞)⁻¹ * μ (start ∩ {ω | history i ω = a})) :
    QuarterLaw μ start bad n := by
  classical
  let := Fintype.ofFinite α
  intro i hi s hs
  let F (a : α) : Set Ω := start ∩ {ω | history i ω = a}
  let u : Finset α := Finset.univ.filter (fun a => ∃ ω ∈ allBad start bad s, history i ω = a)
  have hu : allBad start bad s = ⋃ a ∈ u, F a := by
    ext ω
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hw
      exact ⟨history i ω, Finset.mem_filter.2 ⟨Finset.mem_univ _, ω, hw, rfl⟩, hw.1, rfl⟩
    · rintro ⟨a, ha, hω, he⟩
      obtain ⟨ω', hω', he'⟩ := (Finset.mem_filter.1 ha).2
      exact ⟨hω, fun j hj =>
        (hprior i hi j (Finset.mem_range.1 (hs hj)) ω ω' (he.trans he'.symm)).2 (hω'.2 j hj)⟩
  have hdisj : Set.PairwiseDisjoint (↑u : Set α) F := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun ω ha hb => hab ?_
    exact ha.2.symm.trans hb.2
  have hmeas : ∀ a ∈ u, MeasurableSet (F a) := fun a _ => hstart.inter (hhist i a)
  calc
    μ (allBad start bad s ∩ bad i) = μ (⋃ a ∈ u, F a ∩ bad i) := by
      rw [hu]
      apply congrArg μ
      ext ω
      simp only [mem_inter_iff, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨a, ha, hF⟩, hb⟩
        exact ⟨a, ha, hF, hb⟩
      · rintro ⟨a, ha, hF, hb⟩
        exact ⟨⟨a, ha, hF⟩, hb⟩
    _ ≤ ∑ a ∈ u, μ (F a ∩ bad i) := measure_biUnion_finset_le u _
    _ ≤ ∑ a ∈ u, (4 : ℝ≥0∞)⁻¹ * μ (F a) := Finset.sum_le_sum fun a _ => hnext i hi a
    _ = (4 : ℝ≥0∞)⁻¹ * μ (allBad start bad s) := by
      rw [hu, measure_biUnion_finset hdisj hmeas, Finset.mul_sum]

theorem fixed_bad_positions_le (μ : Measure Ω) (start : Set Ω) (bad : ℕ → Set Ω)
    {n : ℕ} (law : QuarterLaw μ start bad n) (s : Finset ℕ) (hs : s ⊆ Finset.range n) :
    μ (allBad start bad s) ≤ (4 : ℝ≥0∞)⁻¹ ^ s.card * μ start := by
  revert hs
  induction s using Finset.induction_on_max with
  | empty => simp [allBad]
  | insert i s hlt ih =>
    intro his
    have hi : i < n := Finset.mem_range.1 (his (Finset.mem_insert_self i s))
    have hs' : s ⊆ Finset.range i := fun j hj => Finset.mem_range.2 (hlt j hj)
    have hnot : i ∉ s := fun h => (lt_irrefl i) (hlt i h)
    have he : allBad start bad (insert i s) = allBad start bad s ∩ bad i := by
      ext ω
      constructor
      · intro hw
        exact ⟨⟨hw.1, fun j hj => hw.2 j (Finset.mem_insert_of_mem hj)⟩,
          hw.2 i (Finset.mem_insert_self i s)⟩
      · rintro ⟨hw, hbi⟩
        refine ⟨hw.1, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hbi
        · exact hw.2 j hj
    rw [he, Finset.card_insert_of_notMem hnot, pow_succ', mul_assoc]
    exact (law i hi s hs').trans (mul_le_mul_of_nonneg_left (ih (fun j hj =>
      his (Finset.mem_insert_of_mem hj))) zero_le)

theorem batch_failure_le (μ : Measure Ω) (start : Set Ω) (bad : ℕ → Set Ω)
    (h : ℕ) (law : QuarterLaw μ start bad (4*h)) :
    μ (batchFailure start bad h) ≤ (4 : ℝ≥0∞)⁻¹ ^ h * μ start := by
  classical
  let r := Finset.range (4*h)
  let u := r.powersetCard (3*h)
  have hsub : batchFailure start bad h ⊆ ⋃ s ∈ u, allBad start bad s := by
    intro ω hω
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hω.2
    have hmem (j : ℕ) (hj : j ∈ s) := Finset.mem_filter.1 (hs hj)
    exact mem_iUnion.2 ⟨s, mem_iUnion.2
      ⟨Finset.mem_powersetCard.2 ⟨fun j hj => (hmem j hj).1, hcard⟩,
        hω.1, fun j hj => (hmem j hj).2⟩⟩
  have hcount : u.card ≤ 2^(4*h) := by
    calc
      _ ≤ r.powerset.card := Finset.card_le_card fun s hs =>
        Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hs).1
      _ = _ := by simp [r, Finset.card_powerset]
  have hratio : (2 : ℝ≥0∞)^4 * ((4 : ℝ≥0∞)⁻¹)^3 = (4 : ℝ≥0∞)⁻¹ := by
    have hbase : (2 : ℝ≥0∞)^4 = (4 : ℝ≥0∞)^2 := by norm_num
    rw [hbase, pow_succ _ 2, ← ENNReal.inv_pow, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  calc
    _ ≤ μ (⋃ s ∈ u, allBad start bad s) := measure_mono hsub
    _ ≤ ∑ s ∈ u, μ (allBad start bad s) := measure_biUnion_finset_le u _
    _ ≤ ∑ _s ∈ u, (4 : ℝ≥0∞)⁻¹ ^ (3*h) * μ start := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hss, hsc⟩ := Finset.mem_powersetCard.1 hs
      rw [← hsc]
      exact fixed_bad_positions_le μ start bad law s hss
    _ = (u.card : ℝ≥0∞) * ((4 : ℝ≥0∞)⁻¹ ^ (3*h) * μ start) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ≥0∞) ^ (4*h) * ((4 : ℝ≥0∞)⁻¹ ^ (3*h) * μ start) := by
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact_mod_cast hcount
    _ = _ := by
      rw [← mul_assoc, pow_mul (2 : ℝ≥0∞), pow_mul ((4 : ℝ≥0∞)⁻¹), ← mul_pow, hratio]

/-- A size is reached only after its predecessor has executed and failed. The
largest reached size may itself be blocked; `hstep` concerns its predecessor. -/
theorem dyadic_max_tail (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℕ) (H : Ω → ℕ)
    (start : ℕ → Set Ω) (bad : ℕ → ℕ → Set Ω)
    (hsupport : ∀ ω, H ω = 0 ∨ ∃ i, H ω = 2^i)
    (hlaw : ∀ h, B ≤ h → QuarterLaw μ (start h) (bad h) (4*h))
    (hstep : ∀ h, B ≤ h → {ω | H ω = 2*h} ⊆ batchFailure (start h) (bad h) h)
    (hB₀ : 1 ≤ B) (h : ℕ) (hh : 2*B < h) :
    μ {ω | H ω = h} ≤ (2 : ℝ≥0∞)⁻¹ ^ h := by
  by_cases he : {ω | H ω = h}.Nonempty
  · obtain ⟨ω, hω⟩ := he
    change H ω = h at hω
    rcases hsupport ω with hzero | ⟨i, hi⟩
    · omega
    cases i with
    | zero =>
      simp at hi
      omega
    | succ i =>
      have heq : h = 2 * 2^i := by rw [← hω, hi, pow_succ, mul_comm]
      have hB : B ≤ 2^i := by omega
      have htwo : ((2 : ℝ≥0∞)⁻¹)^2 = (4 : ℝ≥0∞)⁻¹ := by
        rw [← ENNReal.inv_pow]
        norm_num
      rw [heq]
      calc
        _ ≤ μ (batchFailure (start (2^i)) (bad (2^i)) (2^i)) := measure_mono (hstep _ hB)
        _ ≤ (4 : ℝ≥0∞)⁻¹ ^ (2^i) * μ (start (2^i)) := batch_failure_le μ _ _ _ (hlaw _ hB)
        _ ≤ (4 : ℝ≥0∞)⁻¹ ^ (2^i) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (prob_le_one (μ := μ) (s := start (2^i)))
              (zero_le : 0 ≤ (4 : ℝ≥0∞)⁻¹ ^ (2^i))
        _ = _ := by rw [pow_mul, htwo]
  · rw [Set.not_nonempty_iff_eq_empty.1 he, measure_empty]
    exact zero_le

end FairDivision.Cake.ProbeTail
