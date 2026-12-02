import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace FairDivision.Addendum.HeterogeneousCollisionLower

open scoped BigOperators

theorem collision_indicator_ge (hits : ℕ) (bound : hits ≤ 8) :
    (hits.choose 2 : ℝ) - 2 * (hits.choose 3 : ℝ) ≤
      (if 2 ≤ hits then 1 else 0) := by
  interval_cases hits <;> norm_num [Nat.choose]

theorem collision_sum_ge {ι : Type*} (bundles : Finset ι) (hits : ι → ℕ)
    (bound : ∀ bundle ∈ bundles, hits bundle ≤ 8) :
    (∑ bundle ∈ bundles, ((hits bundle).choose 2 : ℝ)) -
      2 * (∑ bundle ∈ bundles, ((hits bundle).choose 3 : ℝ)) ≤
      ∑ bundle ∈ bundles, (if 2 ≤ hits bundle then (1 : ℝ) else 0) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun bundle member => collision_indicator_ge _ (bound bundle member)

noncomputable def rho {ι : Type*} (bundles : Finset ι) (occupancy : ι → ℕ)
    (population order : ℕ) : ℝ :=
  (∑ bundle ∈ bundles, ((occupancy bundle).choose order : ℝ)) / population.choose order

private theorem twice_choose_two (size : ℕ) :
    2 * (size.choose 2 : ℝ) = (size : ℝ)^2 - size := by
  cases size with
  | zero => norm_num
  | succ size =>
    have recurrence := Nat.choose_succ_right_eq (size + 1) 1
    rw [Nat.choose_one_right, Nat.add_sub_cancel] at recurrence
    have casted : ((size + 1).choose 2 : ℝ) * 2 = (↑size + 1) * ↑size := by
      exact_mod_cast recurrence
    push_cast
    linarith only [casted, show (↑size + 1 : ℝ)^2 - (↑size + 1) = (↑size + 1) * ↑size by ring]

theorem rho_two_lower {ι : Type*} (bundles : Finset ι) (occupancy : ι → ℕ)
    {population : ℕ} (enough : 2 ≤ population) (nonempty : bundles.Nonempty)
    (total : ∑ bundle ∈ bundles, occupancy bundle = population) :
    ((population : ℝ) - bundles.card) / ((bundles.card : ℝ) * (population - 1 : ℝ)) ≤
      rho bundles occupancy population 2 := by
  have total_real : ∑ bundle ∈ bundles, (occupancy bundle : ℝ) = (population : ℝ) := by
    exact_mod_cast total
  have square := sq_sum_le_card_mul_sum_sq (s := bundles) (f := fun bundle => (occupancy bundle : ℝ))
  rw [total_real] at square
  have twice_sum : 2 * (∑ bundle ∈ bundles, ((occupancy bundle).choose 2 : ℝ)) =
      (∑ bundle ∈ bundles, (occupancy bundle : ℝ)^2) - population := by
    simp_rw [Finset.mul_sum, twice_choose_two, Finset.sum_sub_distrib, total_real]
  have population_gt_one : (1 : ℝ) < population := by exact_mod_cast (by omega : 1 < population)
  have count_pos : (0 : ℝ) < bundles.card := by exact_mod_cast nonempty.card_pos
  have choose_pos : (0 : ℝ) < population.choose 2 := by exact_mod_cast Nat.choose_pos enough
  unfold rho
  apply (div_le_div_iff₀ (mul_pos count_pos (sub_pos.mpr population_gt_one)) choose_pos).2
  suffices 2 * (((population : ℝ) - bundles.card) * (population.choose 2 : ℝ)) ≤
      2 * ((∑ bundle ∈ bundles, ((occupancy bundle).choose 2 : ℝ)) *
        ((bundles.card : ℝ) * (population - 1 : ℝ))) by
    linarith only [this]
  calc
    _ = ((population : ℝ) - bundles.card) * ((population : ℝ)^2 - population) := by
      linear_combination ((population : ℝ) - bundles.card) * twice_choose_two population
    _ ≤ (bundles.card * (∑ bundle ∈ bundles, (occupancy bundle : ℝ)^2) -
        bundles.card * (population : ℝ)) * (population - 1 : ℝ) := by
      have scaled := mul_le_mul_of_nonneg_right square (sub_nonneg.mpr population_gt_one.le)
      linarith only [scaled, show ((population : ℝ) - bundles.card) *
        ((population : ℝ)^2 - population) = ((population : ℝ)^2 -
          bundles.card * (population : ℝ)) * (population - 1 : ℝ) by ring]
    _ = _ := by
      linear_combination -(bundles.card : ℝ) * (population - 1 : ℝ) * twice_sum

theorem rho_three_upper {ι : Type*} (bundles : Finset ι) (occupancy : ι → ℕ)
    {population capacity : ℕ} (enough : 3 ≤ population) (capacity_ge : 2 ≤ capacity)
    (bounded : ∀ bundle ∈ bundles, occupancy bundle ≤ capacity) :
    rho bundles occupancy population 3 ≤
      ((capacity : ℝ) - 2) / ((population : ℝ) - 2) * rho bundles occupancy population 2 := by
  have recurrence (size : ℕ) :
      (size.choose 3 : ℝ) * 3 = (size.choose 2 : ℝ) * (↑(size - 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq size 2
  have summed : (∑ bundle ∈ bundles, ((occupancy bundle).choose 3 : ℝ)) * 3 ≤
      (∑ bundle ∈ bundles, ((occupancy bundle).choose 2 : ℝ)) * ((capacity : ℝ) - 2) := by
    have cap_sub : (↑(capacity - 2 : ℕ) : ℝ) = (capacity : ℝ) - 2 := by
      rw [Nat.cast_sub capacity_ge]
      norm_num
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro bundle member
    rw [recurrence, ← cap_sub]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.sub_le_sub_right (bounded bundle member) 2) (by positivity)
  have triple_pos : (0 : ℝ) < population.choose 3 := by exact_mod_cast Nat.choose_pos enough
  have denom : (population.choose 3 : ℝ) * 3 =
      (population.choose 2 : ℝ) * ((population : ℝ) - 2) := by
    rw [recurrence, Nat.cast_sub (by omega : 2 ≤ population)]
    norm_num
  unfold rho
  rw [div_mul_div_comm, mul_comm ((population : ℝ) - 2), ← denom]
  apply (div_le_div_iff₀ triple_pos (mul_pos triple_pos (by norm_num))).2
  calc
    _ = (population.choose 3 : ℝ) * ((∑ bundle ∈ bundles, ((occupancy bundle).choose 3 : ℝ)) * 3) := by ring
    _ ≤ _ := by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left summed triple_pos.le

theorem sum_choose_hits {α : Type*} [DecidableEq α] (population bundle : Finset α)
    (contained : bundle ⊆ population) {order : ℕ} (order_le : order ≤ 8) :
    (∑ sample ∈ population.powersetCard 8, ((sample ∩ bundle).card.choose order : ℝ)) =
      (bundle.card.choose order : ℝ) * (population.card - order).choose (8 - order) := by
  classical
  calc
    _ = ∑ sample ∈ population.powersetCard 8, ∑ sub ∈ bundle.powersetCard order,
        (if sub ⊆ sample then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro sample _
      rw [← Finset.sum_filter]
      have sets : (bundle.powersetCard order).filter (· ⊆ sample) =
          (sample ∩ bundle).powersetCard order := by
        ext sub
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hbundle, hcard⟩, hsample⟩
          exact ⟨Finset.subset_inter hsample hbundle, hcard⟩
        · rintro ⟨hsub, hcard⟩
          exact ⟨⟨hsub.trans Finset.inter_subset_right, hcard⟩,
            hsub.trans Finset.inter_subset_left⟩
      rw [sets]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ _sub ∈ bundle.powersetCard order,
            ((population.card - order).choose (8 - order) : ℝ) := by
          apply Finset.sum_congr rfl
          intro sub member
          obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp member
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_filter_powersetCard_subset sub population 8 (hsub.trans contained)
              (hcard ▸ order_le), hcard]
        _ = _ := by simp [nsmul_eq_mul]

theorem expected_choose_hits {α ι : Type*} [DecidableEq α] (population : Finset α)
    (indices : Finset ι) (bundles : ι → Finset α)
    (contained : ∀ bundle ∈ indices, bundles bundle ⊆ population)
    (enough : 8 ≤ population.card) {order : ℕ} (order_le : order ≤ 8) :
    (∑ sample ∈ population.powersetCard 8, ∑ bundle ∈ indices,
      ((sample ∩ bundles bundle).card.choose order : ℝ)) / population.card.choose 8 =
      (Nat.choose 8 order : ℝ) * rho indices (fun bundle => (bundles bundle).card)
        population.card order := by
  have positive : (0 : ℝ) < population.card.choose 8 := by
    exact_mod_cast Nat.choose_pos enough
  have order_positive : (0 : ℝ) < population.card.choose order := by
    exact_mod_cast Nat.choose_pos (order_le.trans enough)
  have ratio : ((population.card - order).choose (8 - order) : ℝ) /
      population.card.choose 8 = (Nat.choose 8 order : ℝ) / population.card.choose order := by
    apply (div_eq_div_iff positive.ne' order_positive.ne').2
    have count := Nat.choose_mul (n := population.card) order_le
    exact_mod_cast (show (population.card - order).choose (8 - order) *
        population.card.choose order = Nat.choose 8 order * population.card.choose 8 by
      simpa [Nat.mul_comm] using count.symm)
  rw [Finset.sum_comm, Finset.sum_div, rho, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro bundle member
  rw [sum_choose_hits population (bundles bundle) (contained bundle member) order_le,
    mul_div_assoc, ratio]
  ring

theorem expected_collisions_ge {α ι : Type*} [DecidableEq α] (population : Finset α)
    (indices : Finset ι) (bundles : ι → Finset α)
    (contained : ∀ bundle ∈ indices, bundles bundle ⊆ population)
    (enough : 8 ≤ population.card) :
    28 * rho indices (fun bundle => (bundles bundle).card) population.card 2 -
      112 * rho indices (fun bundle => (bundles bundle).card) population.card 3 ≤
    (∑ sample ∈ population.powersetCard 8, ∑ bundle ∈ indices,
      (if 2 ≤ (sample ∩ bundles bundle).card then (1 : ℝ) else 0)) /
        population.card.choose 8 := by
  have pointwise := fun sample (member : sample ∈ population.powersetCard 8) =>
    collision_sum_ge indices (fun bundle => (sample ∩ bundles bundle).card)
      (fun bundle _ => (Finset.card_le_card Finset.inter_subset_left).trans
        (Finset.mem_powersetCard.mp member).2.le)
  have bound := Finset.sum_le_sum pointwise
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at bound
  have positive : (0 : ℝ) < population.card.choose 8 := by
    exact_mod_cast Nat.choose_pos enough
  have moments := div_le_div_of_nonneg_right bound positive.le
  rw [sub_div, mul_div_assoc,
    expected_choose_hits population indices bundles contained enough (order := 2) (by decide),
    expected_choose_hits population indices bundles contained enough (order := 3) (by decide)]
    at moments
  rw [show (Nat.choose 8 2 : ℝ) = 28 by norm_num [Nat.choose],
    show (Nat.choose 8 3 : ℝ) = 56 by norm_num [Nat.choose]] at moments
  linarith only [moments]

theorem expected_collisions_gt_five_div {α ι : Type*} [DecidableEq α]
    (population : Finset α) (indices : Finset ι) (bundles : ι → Finset α)
    (contained : ∀ bundle ∈ indices, bundles bundle ⊆ population)
    {agents capacity : ℕ} (many : 32 ≤ agents) (capacity_ge : 2 ≤ capacity)
    (counts : indices.card = agents - 1)
    (total : ∑ bundle ∈ indices, (bundles bundle).card = population.card)
    (bounded : ∀ bundle ∈ indices, (bundles bundle).card ≤ capacity)
    (remaining : (capacity : ℝ) * (3 * (agents : ℝ) / 4 - 1) ≤ population.card) :
    5 / (agents : ℝ) <
      (∑ sample ∈ population.powersetCard 8, ∑ bundle ∈ indices,
        (if 2 ≤ (sample ∩ bundles bundle).card then (1 : ℝ) else 0)) /
          population.card.choose 8 := by
  let occupancy := fun bundle => (bundles bundle).card
  have agents_ge : (32 : ℝ) ≤ agents := by exact_mod_cast many
  have agents_pos : (0 : ℝ) < agents := by linarith
  have cap_ge : (2 : ℝ) ≤ capacity := by exact_mod_cast capacity_ge
  have count_eq : (indices.card : ℝ) = (agents : ℝ) - 1 := by
    rw [counts, Nat.cast_sub (by omega : 1 ≤ agents), Nat.cast_one]
  have pop_lower := mul_le_mul_of_nonneg_right cap_ge
    (show 0 ≤ 3 * (agents : ℝ) / 4 - 1 by linarith)
  have enough : 8 ≤ population.card := by
    have : (8 : ℝ) ≤ population.card := by linarith only [pop_lower, remaining, agents_ge]
    exact_mod_cast this
  have count_pos : (0 : ℝ) < indices.card := by linarith only [count_eq, agents_ge]
  have denom_pos : (0 : ℝ) < (indices.card : ℝ) * ((population.card : ℝ) - 1) := by
    apply mul_pos count_pos
    linarith only [pop_lower, remaining, agents_ge]
  have quarter : 1 / (4 * (agents : ℝ)) ≤ rho indices occupancy population.card 2 := by
    refine le_trans ?_ (rho_two_lower indices occupancy (by omega) ?_ total)
    · apply (div_le_div_iff₀ (by positivity) denom_pos).2
      have occupied : (population.card : ℝ) ≤ 4 * ((population.card : ℝ) - indices.card) := by
        linarith only [pop_lower, remaining, count_eq, agents_ge]
      have scaled := mul_le_mul_of_nonneg_right occupied agents_pos.le
      have count_le : (indices.card : ℝ) ≤ agents := by linarith only [count_eq]
      have pop_pos : (0 : ℝ) ≤ (population.card : ℝ) - 1 := by
        linarith only [pop_lower, remaining, agents_ge]
      have prod := mul_le_mul_of_nonneg_right count_le pop_pos
      linarith only [scaled, prod, agents_pos]
    · exact Finset.card_pos.mp (by exact_mod_cast count_pos)
  have pair_nonneg : 0 ≤ rho indices occupancy population.card 2 :=
    le_trans (by positivity) quarter
  have coeff : ((capacity : ℝ) - 2) / ((population.card : ℝ) - 2) ≤ 1 / 22 := by
    apply (div_le_div_iff₀ (by linarith only [pop_lower, remaining, agents_ge]) (by norm_num)).2
    have scaled := mul_le_mul_of_nonneg_left
      (show (23 : ℝ) ≤ 3 * (agents : ℝ) / 4 - 1 by linarith only [agents_ge])
      (show (0 : ℝ) ≤ capacity by linarith only [cap_ge])
    linarith only [scaled, remaining, cap_ge]
  have triple := (rho_three_upper indices occupancy (by omega) capacity_ge bounded).trans
    (mul_le_mul_of_nonneg_right coeff pair_nonneg)
  calc
    5 / (agents : ℝ) = 20 * (1 / (4 * (agents : ℝ))) := by ring
    _ < 22 * (1 / (4 * (agents : ℝ))) := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ ≤ 22 * rho indices occupancy population.card 2 := mul_le_mul_of_nonneg_left quarter (by norm_num)
    _ ≤ 28 * rho indices occupancy population.card 2 -
        112 * rho indices occupancy population.card 3 := by linarith only [triple, pair_nonneg]
    _ ≤ _ := expected_collisions_ge population indices bundles contained enough


end FairDivision.Addendum.HeterogeneousCollisionLower
