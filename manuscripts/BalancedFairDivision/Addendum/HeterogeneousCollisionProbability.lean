import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

namespace FairDivision.Addendum.HeterogeneousCollisionProbability

open scoped BigOperators

noncomputable def average {Ω : Type*} (samples : Finset Ω) (value : Ω → ℝ) : ℝ :=
  (∑ sample ∈ samples, value sample) / samples.card

theorem probability_ge_of_second_moment {Ω : Type*} (samples : Finset Ω)
    (count : Ω → ℝ)
    (nonneg : ∀ sample ∈ samples, 0 ≤ count sample)
    (moment : average samples (fun sample => count sample ^ 2) ≤
      average samples count * (1 + average samples count)) :
    average samples count / (1 + average samples count) ≤
      average samples (fun sample => if 0 < count sample then 1 else 0) := by
  classical
  let support := samples.filter (fun sample => 0 < count sample)
  have sum_eq : ∑ sample ∈ support, count sample = ∑ sample ∈ samples, count sample := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro sample member outside
    have not_pos : ¬ 0 < count sample := fun pos => outside (Finset.mem_filter.mpr ⟨member, pos⟩)
    exact le_antisymm (le_of_not_gt not_pos) (nonneg sample member)
  have square_le : ∑ sample ∈ support, count sample ^ 2 ≤ ∑ sample ∈ samples, count sample ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun sample _ _ => sq_nonneg _)
  have cs := (sq_sum_le_card_mul_sum_sq (s := support) (f := count)).trans
    (mul_le_mul_of_nonneg_left square_le (Nat.cast_nonneg _))
  rw [sum_eq] at cs
  have indicator_sum : ∑ sample ∈ samples, (if 0 < count sample then (1 : ℝ) else 0) =
      (support.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [support]
  by_cases empty : samples.Nonempty
  · have card_pos : (0 : ℝ) < samples.card := by exact_mod_cast empty.card_pos
    have mean_nonneg : 0 ≤ average samples count :=
      div_nonneg (Finset.sum_nonneg nonneg) card_pos.le
    have avg_cs : average samples count ^ 2 ≤
        ((support.card : ℝ) / samples.card) * average samples (fun sample => count sample ^ 2) := by
      unfold average
      rw [div_pow, ← mul_div_mul_comm]
      simpa only [pow_two] using div_le_div_of_nonneg_right cs (pow_nonneg card_pos.le 2)
    have support_nonneg : 0 ≤ (support.card : ℝ) / samples.card := by positivity
    have bound := avg_cs.trans (mul_le_mul_of_nonneg_left moment support_nonneg)
    have probability_eq : (average samples fun sample => if 0 < count sample then 1 else 0) =
        (support.card : ℝ) / samples.card := by
      unfold average
      rw [indicator_sum]
    rw [probability_eq]
    by_cases zero : average samples count = 0
    · simpa [zero] using support_nonneg
    · have mean_pos := lt_of_le_of_ne mean_nonneg (Ne.symm zero)
      apply (div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one mean_nonneg)).2
      apply (mul_le_mul_iff_right₀ mean_pos).mp
      calc
        _ = average samples count ^ 2 := by ring
        _ ≤ _ := bound.trans_eq (by ring)
  · simp [Finset.not_nonempty_iff_eq_empty.mp empty, average]

theorem covariance_nonpos_of_conditional {Ω κ : Type*} [DecidableEq κ]
    (samples : Finset Ω) (statistic : Ω → κ) (first conditional : κ → ℝ) (second : Ω → ℝ)
    (opposite : AntivaryOn (conditional ∘ statistic) (first ∘ statistic) (samples : Set Ω))
    (law : ∀ label ∈ samples.image statistic,
      (∑ sample ∈ samples.filter (fun sample => statistic sample = label), second sample) =
        ∑ _sample ∈ samples.filter (fun sample => statistic sample = label), conditional label) :
    average samples (fun sample => first (statistic sample) * second sample) ≤
      average samples (first ∘ statistic) * average samples second := by
  classical
  have replace (weight : κ → ℝ) :
      (∑ sample ∈ samples, weight (statistic sample) * second sample) =
        ∑ sample ∈ samples, weight (statistic sample) * conditional (statistic sample) := by
    have maps : ∀ sample ∈ samples, statistic sample ∈ samples.image statistic :=
      fun sample member => Finset.mem_image_of_mem statistic member
    rw [← Finset.sum_fiberwise_of_maps_to maps (fun sample => weight (statistic sample) * second sample),
      ← Finset.sum_fiberwise_of_maps_to maps
        (fun sample => weight (statistic sample) * conditional (statistic sample))]
    apply Finset.sum_congr rfl
    intro label member
    calc
      _ = weight label * ∑ sample ∈ samples.filter (fun sample => statistic sample = label),
          second sample := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun sample fiber => by rw [(Finset.mem_filter.mp fiber).2]
      _ = weight label * ∑ sample ∈ samples.filter (fun sample => statistic sample = label),
          conditional label := by rw [law label member]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun sample fiber => by rw [(Finset.mem_filter.mp fiber).2]
  have marginal : (∑ sample ∈ samples, second sample) =
      ∑ sample ∈ samples, conditional (statistic sample) := by
    simpa only [one_mul] using replace (fun _ => 1)
  have raw := opposite.card_mul_sum_le_sum_mul_sum
  simp only [Function.comp_apply, mul_comm (conditional _) (first _)] at raw
  by_cases nonempty : samples.Nonempty
  · have card_pos : (0 : ℝ) < samples.card := by exact_mod_cast nonempty.card_pos
    unfold average
    rw [replace first, marginal, ← mul_div_mul_comm, div_le_div_iff₀ card_pos (mul_pos card_pos card_pos)]
    simp only [Function.comp_apply]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right raw card_pos.le
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty, average]

private theorem average_sum {Ω ι : Type*} (samples : Finset Ω) (indices : Finset ι)
    (value : Ω → ι → ℝ) :
    average samples (fun sample => ∑ index ∈ indices, value sample index) =
      ∑ index ∈ indices, average samples (fun sample => value sample index) := by
  unfold average
  rw [Finset.sum_comm, Finset.sum_div]

theorem probability_ge_of_pairwise {Ω ι : Type*} (samples : Finset Ω) (indices : Finset ι)
    (indicator : Ω → ι → ℝ) (binary : ∀ sample index, indicator sample index = 0 ∨
      indicator sample index = 1)
    (pairwise : ∀ first ∈ indices, ∀ second ∈ indices, first ≠ second →
      average samples (fun sample => indicator sample first * indicator sample second) ≤
        average samples (fun sample => indicator sample first) *
          average samples (fun sample => indicator sample second)) :
    let count := fun sample => ∑ index ∈ indices, indicator sample index
    average samples count / (1 + average samples count) ≤
      average samples (fun sample => if 0 < count sample then 1 else 0) := by
  classical
  let count := fun sample => ∑ index ∈ indices, indicator sample index
  let mean := fun index => average samples (fun sample => indicator sample index)
  change average samples count / (1 + average samples count) ≤ _
  apply probability_ge_of_second_moment
  · exact fun sample _ => Finset.sum_nonneg fun index _ => by
      rcases binary sample index with value | value <;> simp [value]
  have pointwise (first second : ι) (hfirst : first ∈ indices) (hsecond : second ∈ indices) :
      average samples (fun sample => indicator sample first * indicator sample second) ≤
        mean first * mean second + (if first = second then mean first else 0) := by
    by_cases equal : first = second
    · subst second
      have idempotent (sample : Ω) : indicator sample first * indicator sample first =
          indicator sample first := by
        rcases binary sample first with value | value <;> simp [value]
      simp only [idempotent]
      change mean first ≤ mean first * mean first + mean first
      linarith only [mul_self_nonneg (mean first)]
    · simpa only [ite_eq_right equal, add_zero] using pairwise first hfirst second hsecond equal
  have mean_eq : average samples count = ∑ index ∈ indices, mean index :=
    average_sum samples indices indicator
  calc
    average samples (fun sample => count sample ^ 2) =
        ∑ first ∈ indices, ∑ second ∈ indices,
          average samples (fun sample => indicator sample first * indicator sample second) := by
      simp only [count, pow_two, Finset.sum_mul_sum, average_sum]
    _ ≤ ∑ first ∈ indices, ∑ second ∈ indices,
          (mean first * mean second + (if first = second then mean first else 0)) :=
      Finset.sum_le_sum fun first hfirst =>
        Finset.sum_le_sum fun second hsecond => pointwise first second hfirst hsecond
    _ = average samples count * (1 + average samples count) := by
      simp_rw [Finset.sum_add_distrib]
      rw [← Finset.sum_mul_sum, mean_eq]
      have diagonal (first : ι) (member : first ∈ indices) :
          (∑ second ∈ indices, if first = second then mean first else 0) = mean first := by
        simp [Finset.sum_ite_eq, member]
      rw [Finset.sum_congr rfl diagonal]
      ring

theorem average_powersetCard_mono {α : Type*} [DecidableEq α] (population : Finset α)
    (value : Finset α → ℝ) (increasing : Monotone value) {small large : ℕ}
    (ordered : small ≤ large) (feasible : large ≤ population.card) :
    average (population.powersetCard small) value ≤ average (population.powersetCard large) value := by
  let lower := population.powersetCard small
  let upper := population.powersetCard large
  let extensions := (population.card - small).choose (large - small)
  let restrictions := large.choose small
  have rows : (∑ part ∈ lower, ∑ whole ∈ upper, if part ⊆ whole then value part else 0) =
      (extensions : ℝ) * ∑ part ∈ lower, value part := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro part member
    obtain ⟨contained, sized⟩ := Finset.mem_powersetCard.mp member
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Finset.card_filter_powersetCard_subset part population large contained (sized ▸ ordered), sized]
  have cols : (∑ part ∈ lower, ∑ whole ∈ upper, if part ⊆ whole then value whole else 0) =
      (restrictions : ℝ) * ∑ whole ∈ upper, value whole := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro whole member
    obtain ⟨contained, sized⟩ := Finset.mem_powersetCard.mp member
    have filter_eq : lower.filter (· ⊆ whole) = whole.powersetCard small := by
      ext part
      simp only [lower, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans contained, h.2⟩, h.1⟩⟩
    rw [← Finset.sum_filter, filter_eq, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, sized]
  have compare : (extensions : ℝ) * (∑ part ∈ lower, value part) ≤
      (restrictions : ℝ) * ∑ whole ∈ upper, value whole := by
    rw [← rows, ← cols]
    apply Finset.sum_le_sum
    intro part _
    apply Finset.sum_le_sum
    intro whole _
    split_ifs with contained
    · exact increasing contained
    · rfl
  have regular : (restrictions : ℝ) * upper.card = (extensions : ℝ) * lower.card := by
    simp only [lower, upper, Finset.card_powersetCard]
    exact_mod_cast (show restrictions * population.card.choose large =
      extensions * population.card.choose small by
        simpa only [extensions, restrictions, Nat.mul_comm] using
          (Nat.choose_mul (n := population.card) ordered))
  have extensions_pos : (0 : ℝ) < extensions := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right feasible small)
  have lower_pos : (0 : ℝ) < lower.card := by
    exact_mod_cast (Finset.powersetCard_nonempty.mpr (ordered.trans feasible)).card_pos
  have upper_pos : (0 : ℝ) < upper.card := by
    exact_mod_cast (Finset.powersetCard_nonempty.mpr feasible).card_pos
  change average lower value ≤ average upper value
  unfold average
  apply (div_le_div_iff₀ lower_pos upper_pos).2
  apply (mul_le_mul_iff_right₀ extensions_pos).mp
  calc
    _ = ((extensions : ℝ) * ∑ part ∈ lower, value part) * upper.card := by ring
    _ ≤ ((restrictions : ℝ) * ∑ whole ∈ upper, value whole) * upper.card :=
      mul_le_mul_of_nonneg_right compare upper_pos.le
    _ = (∑ whole ∈ upper, value whole) * ((restrictions : ℝ) * upper.card) := by ring
    _ = _ := by rw [regular]; ring

def collision {α : Type*} [DecidableEq α] (sample bundle : Finset α) : ℝ :=
  if 2 ≤ (sample ∩ bundle).card then 1 else 0

private theorem collision_mono {α : Type*} [DecidableEq α] (bundle : Finset α) :
    Monotone (fun sample => collision sample bundle) := by
  intro small large contained
  have hits : (small ∩ bundle).card ≤ (large ∩ bundle).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right contained)
  simp only [collision]
  split_ifs <;> grind

private theorem conditional_collision_law {α : Type*} [DecidableEq α]
    (population first second hit : Finset α) (draws : ℕ)
    (hit_pop : hit ⊆ population) (hit_first : hit ⊆ first) (hit_size : hit.card ≤ draws)
    (separate : Disjoint first second) :
    let fiber := (population.powersetCard draws).filter (fun sample => sample ∩ first = hit)
    let outside := (population \ first).powersetCard (draws - hit.card)
    (∑ sample ∈ fiber, collision sample second) =
      ∑ _sample ∈ fiber, average outside (fun sample => collision sample second) := by
  let fiber := (population.powersetCard draws).filter (fun sample => sample ∩ first = hit)
  let outside := (population \ first).powersetCard (draws - hit.card)
  change (∑ sample ∈ fiber, collision sample second) =
    ∑ _sample ∈ fiber, average outside (fun sample => collision sample second)
  have restricted : fiber = ((population \ (first \ hit)).powersetCard draws).filter (hit ⊆ ·) := by
    ext sample
    simp only [fiber, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨contained, sized⟩, intersection⟩
      refine ⟨⟨?_, sized⟩, ?_⟩
      · intro item member
        refine Finset.mem_sdiff.mpr ⟨contained member, ?_⟩
        intro excluded
        have in_hit : item ∈ hit := by
          rw [← intersection]
          exact Finset.mem_inter.mpr ⟨member, (Finset.mem_sdiff.mp excluded).1⟩
        exact (Finset.mem_sdiff.mp excluded).2 in_hit
      · rw [← intersection]
        exact Finset.inter_subset_left
    · rintro ⟨⟨contained, sized⟩, includes⟩
      refine ⟨⟨contained.trans Finset.sdiff_subset, sized⟩, ?_⟩
      apply le_antisymm ?_ (Finset.subset_inter includes hit_first)
      intro item member
      obtain ⟨in_sample, in_first⟩ := Finset.mem_inter.mp member
      by_contra absent
      exact (Finset.mem_sdiff.mp (contained in_sample)).2 (Finset.mem_sdiff.mpr ⟨in_first, absent⟩)
  have hit_allowed : hit ⊆ population \ (first \ hit) := by
    intro item member
    exact Finset.mem_sdiff.mpr ⟨hit_pop member, fun excluded => (Finset.mem_sdiff.mp excluded).2 member⟩
  have complement : (population \ (first \ hit)) \ hit = population \ first := by
    ext item
    by_cases member : item ∈ hit
    · simp [member, hit_first member]
    · simp [member]
  have fiber_eq : fiber = outside.image (· ∪ hit) := by
    rw [restricted, Finset.filter_powersetCard_subset hit _ draws hit_allowed hit_size, complement]
  have recover (part : Finset α) (member : part ∈ outside) : (part ∪ hit) \ hit = part := by
    have apart : Disjoint part first := by
      apply Finset.disjoint_left.mpr
      intro item in_part in_first
      exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp member).1 in_part)).2 in_first
    exact Finset.union_sdiff_cancel_right (apart.mono_right hit_first)
  have injective : Set.InjOn (· ∪ hit) (outside : Set (Finset α)) := by
    intro left hleft right hright equal
    change left ∪ hit = right ∪ hit at equal
    rw [← recover left hleft, ← recover right hright, equal]
  have unchanged (part : Finset α) : collision (part ∪ hit) second = collision part second := by
    have empty : hit ∩ second = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (separate.mono_left hit_first)
    simp [collision, Finset.union_inter_distrib_right, empty]
  rw [fiber_eq, Finset.sum_image injective, Finset.sum_const, nsmul_eq_mul,
    Finset.card_image_of_injOn injective]
  simp only [unchanged, average]
  by_cases nonempty : outside.Nonempty
  · have card_ne : (outside.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nonempty.card_ne_zero
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ card_ne]
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

theorem collision_covariance_nonpos {α : Type*} [DecidableEq α]
    (population first second : Finset α) (draws : ℕ) (separate : Disjoint first second) :
    let samples := population.powersetCard draws
    average samples (fun sample => collision sample first * collision sample second) ≤
      average samples (fun sample => collision sample first) *
        average samples (fun sample => collision sample second) := by
  let samples := population.powersetCard draws
  let hits := fun sample : Finset α => sample ∩ first
  let threshold := fun hit : Finset α => if 2 ≤ hit.card then (1 : ℝ) else 0
  let conditional := fun hit : Finset α =>
    average ((population \ first).powersetCard (draws - hit.card)) (fun sample => collision sample second)
  refine covariance_nonpos_of_conditional samples hits threshold conditional
    (fun sample => collision sample second) ?_ ?_
  · intro left member_left right _member_right order
    have hits_order : (hits left).card ≤ (hits right).card := by
      simp only [Function.comp_apply, threshold] at order
      split_ifs at order <;> norm_num at order
      omega
    have feasible : draws - (hits left).card ≤ (population \ first).card := by
      obtain ⟨inside, sized⟩ := Finset.mem_powersetCard.mp member_left
      have split := Finset.card_sdiff_add_card_inter left first
      have complement_le := Finset.card_le_card (Finset.sdiff_subset_sdiff_left first inside)
      change draws - (left ∩ first).card ≤ (population \ first).card
      omega
    exact average_powersetCard_mono _ _ (collision_mono second)
      (Nat.sub_le_sub_left hits_order draws) feasible
  · intro hit member
    obtain ⟨sample, sampled, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨inside, sized⟩ := Finset.mem_powersetCard.mp sampled
    exact conditional_collision_law population first second (hits sample) draws
      (Finset.inter_subset_left.trans inside) Finset.inter_subset_right
      ((Finset.card_le_card Finset.inter_subset_left).trans sized.le) separate

theorem collision_probability_ge {α ι : Type*} [DecidableEq α] (population : Finset α)
    (indices : Finset ι) (bundles : ι → Finset α)
    (separate : ∀ first ∈ indices, ∀ second ∈ indices, first ≠ second →
      Disjoint (bundles first) (bundles second)) :
    let samples := population.powersetCard 8
    let count := fun sample => ∑ index ∈ indices, collision sample (bundles index)
    average samples count / (1 + average samples count) ≤
      average samples (fun sample => if 0 < count sample then 1 else 0) := by
  apply probability_ge_of_pairwise
  · intro sample index
    unfold collision
    split_ifs <;> simp
  · intro first hfirst second hsecond different
    exact collision_covariance_nonpos population (bundles first) (bundles second) 8
      (separate first hfirst second hsecond different)

open scoped Classical in
theorem average_indicator_eq_uniformOfFinset {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (samples : Finset Ω) (event : Set Ω) :
    average samples (fun sample => if sample ∈ event then 1 else 0) =
      (MeasureTheory.Measure.uniformOfFinset samples event).toReal := by
  unfold average
  rw [MeasureTheory.Measure.uniformOfFinset_apply, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem collision_probability_ge_uniform {α ι : Type*} [DecidableEq α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] (population : Finset α)
    (indices : Finset ι) (bundles : ι → Finset α)
    (separate : ∀ first ∈ indices, ∀ second ∈ indices, first ≠ second →
      Disjoint (bundles first) (bundles second)) :
    let samples := population.powersetCard 8
    let count := fun sample => ∑ index ∈ indices, collision sample (bundles index)
    average samples count / (1 + average samples count) ≤
      (MeasureTheory.Measure.uniformOfFinset samples {sample | 0 < count sample}).toReal := by
  let samples := population.powersetCard 8
  let count := fun sample => ∑ index ∈ indices, collision sample (bundles index)
  exact (collision_probability_ge population indices bundles separate).trans_eq
    (average_indicator_eq_uniformOfFinset samples {sample | 0 < count sample})


end FairDivision.Addendum.HeterogeneousCollisionProbability
