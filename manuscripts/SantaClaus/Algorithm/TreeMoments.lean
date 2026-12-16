import SantaClaus.Algorithm.Moments

/-! The weighted load bound by induction on conditional products.
Multiplying independent conditional pairs preserves the estimate with
one factor of E[Φ]. At most a factor two is paid at each level. -/
noncomputable section
namespace SantaClaus
variable {ι : Type*}

theorem productBound_prod (s : Finset ι) (h : ℕ) (a : ι → DualNumber ℝ) (w : ι → ℝ)
    (ha : ∀ i ∈ s, ProductBound h (w i) (a i)) :
    ProductBound h (∑ i ∈ s, w i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ProductBound]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact productBound_mul (ha i (Finset.mem_insert_self _ _))
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

/-- Combine the normalized contributions from a selected nonroot node. -/
theorem child_moment_fst (s : Finset ι) (a : ι → DualNumber ℝ) (U ρ : ι → ℝ)
    {d u w : ℝ} (hd : 0 ≤ d) (hu : d + ∑ i ∈ s, ρ i * U i ≤ u) (hu' : u ≤ 3)
    (hρ : ∀ i ∈ s, 0 ≤ ρ i)
    (ha : ∀ i ∈ s, 1 ≤ (a i).fst ∧ (a i).fst ≤ 1 + U i/8) :
    (nodeMoment d w * (∏ i ∈ s, keepMoment (ρ i / 4) (a i))).fst ≤ 1 + u/8 := by
  have hc (i : ι) (hi : i ∈ s) : 0 ≤ ρ i * U i := by
    obtain ⟨h₀, h₁⟩ := ha i hi
    exact mul_nonneg (hρ i hi) (by linarith)
  have h₀ (i : ι) (hi : i ∈ s) : 0 ≤ (keepMoment (ρ i / 4) (a i)).fst := by
    change 0 ≤ 1 + ρ i / 4 * ((a i).fst - 1)
    exact add_nonneg zero_le_one (mul_nonneg (div_nonneg (hρ i hi) (by norm_num))
      (sub_nonneg.mpr (ha i hi).1))
  have hb (i : ι) (hi : i ∈ s) :
      (keepMoment (ρ i / 4) (a i)).fst ≤ 1 + ρ i * U i / 32 := by
    change 1 + ρ i / 4 * ((a i).fst - 1) ≤ _
    linarith [mul_le_mul_of_nonneg_left (ha i hi).2 (hρ i hi)]
  rw [TrivSqZeroExt.fst_mul, moment_fst_prod]
  have hu₀ : 0 ≤ u := (add_nonneg hd (Finset.sum_nonneg hc)).trans hu
  exact (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ h₀ hb)
    (show (0 : ℝ) ≤ 1 + d/16 by positivity)).trans
      ((branch_product_bound s (fun i => ρ i * U i) hc hd hu).trans (branch_exp_bound hu₀ hu'))

/-- Root coins have no thinning factor. -/
theorem root_moment_fst (s : Finset ι) (a : ι → DualNumber ℝ) (U p : ι → ℝ)
    (hu : ∑ i ∈ s, p i * U i ≤ 2) (hp : ∀ i ∈ s, 0 ≤ p i)
    (ha : ∀ i ∈ s, 1 ≤ (a i).fst ∧ (a i).fst ≤ 1 + U i/8) :
    (∏ i ∈ s, keepMoment (p i) (a i)).fst ≤ 2 := by
  have h₀ (i : ι) (hi : i ∈ s) : 0 ≤ (keepMoment (p i) (a i)).fst :=
    add_nonneg zero_le_one (mul_nonneg (hp i hi) (sub_nonneg.mpr (ha i hi).1))
  have hb (i : ι) (hi : i ∈ s) :
      (keepMoment (p i) (a i)).fst ≤ Real.exp (p i * U i / 8) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    change 1 + p i * ((a i).fst - 1) ≤ _
    linarith [mul_le_mul_of_nonneg_left (ha i hi).2 (hp i hi)]
  rw [moment_fst_prod]
  refine (Finset.prod_le_prod₀ h₀ hb).trans ?_
  rw [← Real.exp_sum, ← Finset.sum_div]
  refine (Real.exp_le_exp.mpr (show _ ≤ 1/4 by linarith)).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

end SantaClaus
