import FairDivision.Markets.Matching.WeightMap
import FairDivision.Markets.Matching.DivisibleExactMassBridge
import FairDivision.Computation.Optimization.Duality.BoundedDual

/-! The square welfare LP and envy update as one clipped affine map. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

open FairDivision.FE.Hardness
open FairDivision.Optimization

structure State (N : ℕ) where
  allocation : Fin N → Fin N → ℝ
  rowPrice : Fin N → ℝ
  columnPrice : Fin N → ℝ
  weight : Fin N → ℝ

noncomputable def update {N : ℕ} (v : Fin N → Fin N → ℝ) (δ P : ℝ)
    (s : State N) : State N where
  allocation i g :=
    clip 0 2 (s.allocation i g + s.weight i * v i g - s.rowPrice i - s.columnPrice g)
  rowPrice i := clip (-P) P (s.rowPrice i + (∑ g : Fin N, s.allocation i g) - 1)
  columnPrice g := clip (-P) P (s.columnPrice g + (∑ i : Fin N, s.allocation i g) - 1)
  weight := envyUpdate v s.allocation δ s.weight

private theorem interior_optimal_dual {N : ℕ} (hn : 0 < N)
    (v : Fin N → Fin N → ℝ) (w : Fin N → ℝ) (P C : ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hb : ∀ i g, |v i g| ≤ C)
    (hP : 3 * C < P) :
    ∃ (x : Fin N → Fin N → ℝ) (ξ p : Fin N → ℝ),
      IsMatchingFractional x ∧ (∀ i, |ξ i| < P) ∧ (∀ g, |p g| < P) ∧
      DualFeasible v w ξ p ∧ (∑ i, ξ i) + ∑ g, p g = weightedWelfare v w x := by
  have hcb (i g : Fin N) : |w i * v i g| ≤ C := by
    rw [abs_mul, abs_of_nonneg (hw i).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw i).2).trans (hb i g)
  obtain ⟨A, hA, ξ, p, hd, heq, hξ, hp⟩ :=
    exists_bounded_integral_dual_optimum hn le_rfl v w C hcb
  let x := integralFractional A
  have hx := balancedFractional_equalMass_of_divisible (dvd_refl N) x
    (balanced_integral_fractional A hA)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb ⟨0, hn⟩ ⟨0, hn⟩)
  have hNc : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hle : weightedWelfare v w x ≤ (∑ i, ξ i) + ∑ g, p g := by
    simpa [divisibleDualObjective, hNc, add_comm] using divisible_weak_duality v w ξ p x hx hd
  have hge : (∑ i, ξ i) + (∑ g, p g) ≤ weightedWelfare v w x := by
    change _ ≤ weightedWelfare v w (integralFractional A)
    rw [← heq]
    have hnonneg : 0 ≤ ∑ i : Fin N, max (ξ i) 0 :=
      Finset.sum_nonneg (fun i _ => le_max_right _ _)
    simp only [balancedDualObjective, Nat.div_self hn, Nat.cast_one, one_mul,
      Finset.sum_add_distrib]
    linarith
  exact ⟨x, ξ, p, (matching_iff_equal_mass x).mpr hx,
    fun i => (hξ i).trans_lt (by linarith), fun g => (hp g).trans_lt hP,
    hd, le_antisymm hge hle⟩

private noncomputable def lagrangian {N : ℕ} (v z : Fin N → Fin N → ℝ)
    (w ξ p : Fin N → ℝ) : ℝ :=
  weightedWelfare v w z - (∑ i, ξ i * ((∑ g, z i g) - 1)) -
    ∑ g, p g * ((∑ i, z i g) - 1)

private theorem lagrangian_eq {N : ℕ} (v z : Fin N → Fin N → ℝ)
    (w ξ p : Fin N → ℝ) :
    lagrangian v z w ξ p = (∑ i, ∑ g, (w i * v i g - ξ i - p g) * z i g) +
      (∑ i, ξ i) + ∑ g, p g := by
  have hcost (i : Fin N) :
      w i * (∑ g, z i g * v i g) = ∑ g, w i * v i g * z i g := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  unfold lagrangian weightedWelfare fractionalValue
  simp only [hcost, sub_mul, mul_sub, Finset.mul_sum, mul_one, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun g i => p g * z i g)]
  ring

private theorem primal_clip_le {u d y : ℝ} (h : clip 0 2 (u + d) = u)
    (hy : y ∈ Set.Icc (0 : ℝ) 2) : d * y ≤ d * u := by
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · rw [clip_fixed_of_step_neg (by norm_num) h hneg]
    exact mul_le_mul_of_nonpos_left hy.1 hneg.le
  · simp
  · rw [clip_fixed_of_step_pos h hpos]
    exact mul_le_mul_of_nonneg_left hy.2 hpos.le

private theorem dual_clip_ge {P u d a : ℝ} (hP : 0 ≤ P)
    (h : clip (-P) P (u + d) = u) (ha : |a| < P) :
    a * d ≤ u * d ∧ (d ≠ 0 → a * d < u * d) := by
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · have heq := clip_fixed_of_step_neg (by linarith) h hneg
    have hr := mul_lt_mul_of_neg_right (abs_lt.mp ha).1 hneg
    rw [heq]
    exact ⟨hr.le, fun _ => hr⟩
  · simp
  · have heq := clip_fixed_of_step_pos h hpos
    have hr := mul_lt_mul_of_pos_right (abs_lt.mp ha).2 hpos
    rw [heq]
    exact ⟨hr.le, fun _ => hr⟩

theorem fixed_point_welfare {N : ℕ} (hn : 0 < N)
    (v : Fin N → Fin N → ℝ) (δ P C : ℝ) (s : State N)
    (hδ : 0 < δ) (hb : ∀ i g, |v i g| ≤ C)
    (hP : 4 * ((N + 1 : ℕ) : ℝ) * C < P)
    (hs : update v δ P s = s) :
    WelfareOptimum v s.allocation s.weight ∧
      TightMatchingDual v s.allocation s.weight s.rowPrice s.columnPrice := by
  let z := s.allocation
  let w := s.weight
  let ξ := s.rowPrice
  let p := s.columnPrice
  let rd (i : Fin N) := (∑ g, z i g) - 1
  let cd (g : Fin N) := (∑ i, z i g) - 1
  let d (i g : Fin N) := w i * v i g - ξ i - p g
  have shift (i g : Fin N) : clip 0 2 (z i g + d i g) = z i g := by
    have h := congrArg (fun y : State N => y.allocation i g) hs
    have he : z i g + d i g = z i g + w i * v i g - ξ i - p g := by
      dsimp [d]
      ring
    rw [he]
    exact h
  have rfix (i : Fin N) : clip (-P) P (ξ i + rd i) = ξ i := by
    have h := congrArg (fun y : State N => y.rowPrice i) hs
    simpa only [update, ξ, rd, z, add_sub_assoc] using h
  have cfix (g : Fin N) : clip (-P) P (p g + cd g) = p g := by
    have h := congrArg (fun y : State N => y.columnPrice g) hs
    simpa only [update, p, cd, z, add_sub_assoc] using h
  have hw (i : Fin N) : 0 ≤ w i ∧ w i ≤ 1 := by
    have h := congrArg (fun y : State N => y.weight i) hs
    change min 1 _ = w i at h
    exact ⟨(le_min (by norm_num : (0 : ℝ) ≤ 1) (hδ.le.trans (le_max_left _ _))).trans h.le,
      h.ge.trans (min_le_left _ _)⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb ⟨0, hn⟩ ⟨0, hn⟩)
  have hP' : 3 * C < P := by
    push_cast at hP
    nlinarith [Nat.cast_nonneg (α := ℝ) N, mul_nonneg hC (Nat.cast_nonneg (α := ℝ) N)]
  have hP₀ : 0 ≤ P := by linarith
  obtain ⟨y, a, b, hy, ha, hb', hdual, hopt⟩ := interior_optimal_dual hn v w P C hw hb hP'
  have hz0 (i g : Fin N) : 0 ≤ z i g := (clip_fixed_bounds (by norm_num) (shift i g)).1
  have hyle (i g : Fin N) : y i g ≤ 1 :=
    (Finset.single_le_sum (s := Finset.univ) (fun k _ => hy.1 i k) (Finset.mem_univ g)).trans_eq
      (hy.2.1 i)
  have hr (i : Fin N) := dual_clip_ge hP₀ (rfix i) (ha i)
  have hc (g : Fin N) := dual_clip_ge hP₀ (cfix g) (hb' g)
  have hzmax : lagrangian v y w ξ p ≤ lagrangian v z w ξ p := by
    rw [lagrangian_eq, lagrangian_eq]
    apply add_le_add_left
    apply add_le_add_left
    apply Finset.sum_le_sum
    intro i _
    exact Finset.sum_le_sum fun g _ => primal_clip_le (shift i g) ⟨hy.1 i g, (hyle i g).trans (by norm_num)⟩
  have hrSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hr i).1)
  have hcSum := Finset.sum_le_sum (s := Finset.univ) (fun g _ => (hc g).1)
  have hdualmin : lagrangian v z w ξ p ≤ lagrangian v z w a b := by
    change weightedWelfare v w z - (∑ i, ξ i * rd i) - (∑ g, p g * cd g) ≤
      weightedWelfare v w z - (∑ i, a i * rd i) - (∑ g, b g * cd g)
    linarith only [hrSum, hcSum]
  have hdualbound : lagrangian v z w a b ≤ weightedWelfare v w y := by
    rw [lagrangian_eq, ← hopt]
    have hgrad : (∑ i, ∑ g, (w i * v i g - a i - b g) * z i g) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      exact Finset.sum_nonpos (fun g _ =>
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hdual i g]) (hz0 i g))
    linarith
  have hprimalval : lagrangian v y w ξ p = weightedWelfare v w y := by
    simp [lagrangian, hy.2.1, hy.2.2]
  have hLag := le_antisymm hdualmin ((hdualbound.trans_eq hprimalval.symm).trans hzmax)
  change weightedWelfare v w z - (∑ i, ξ i * rd i) - (∑ g, p g * cd g) =
    weightedWelfare v w z - (∑ i, a i * rd i) - (∑ g, b g * cd g) at hLag
  have hrSumEq : (∑ i, a i * rd i) = ∑ i, ξ i * rd i := by linarith
  have hcSumEq : (∑ g, b g * cd g) = ∑ g, p g * cd g := by linarith
  have hrZero (i : Fin N) : rd i = 0 := by
    by_contra hnz
    exact ((hr i).2 hnz).ne ((Finset.sum_eq_sum_iff_of_le (fun j _ => (hr j).1)).mp
      hrSumEq i (Finset.mem_univ i))
  have hcZero (g : Fin N) : cd g = 0 := by
    by_contra hnz
    exact ((hc g).2 hnz).ne ((Finset.sum_eq_sum_iff_of_le (fun j _ => (hc j).1)).mp
      hcSumEq g (Finset.mem_univ g))
  have hz : IsMatchingFractional z := ⟨hz0,
    fun i => sub_eq_zero.mp (hrZero i), fun g => sub_eq_zero.mp (hcZero g)⟩
  have hdual' : DualFeasible v w ξ p := by
    intro i g
    by_contra! h
    have h2 := clip_fixed_of_step_pos (shift i g) (show 0 < d i g by dsimp [d]; linarith)
    have hle := (Finset.single_le_sum (s := Finset.univ) (fun k _ => hz.1 i k)
      (Finset.mem_univ g)).trans_eq (hz.2.1 i)
    linarith
  have ht (i g : Fin N) (h : 0 < z i g) : w i * v i g = ξ i + p g := by
    apply le_antisymm (hdual' i g)
    by_contra! hgt
    have h0 := clip_fixed_of_step_neg (by norm_num) (shift i g)
      (show d i g < 0 by dsimp [d]; linarith)
    linarith
  refine ⟨⟨hz, fun y hy => ?_⟩, hdual', ht⟩
  have hh := divisible_welfare_eq_dual_of_supported v w ξ p z
    ((matching_iff_equal_mass z).mp hz)
    (fun i g h => ht i g (lt_of_le_of_ne (hz.1 i g) h.symm))
  exact (divisible_weak_duality v w ξ p y ((matching_iff_equal_mass y).mp hy) hdual').trans_eq hh.symm

theorem square_solution_of_fixed_point {N : ℕ} (hn : 0 < N)
    (v : Fin N → Fin N → ℝ) (ρ δ P C : ℝ) (s : State N)
    (hρ : RatioSeparator v ρ) (hδ : 0 < δ) (hfloor : δ < ρ ^ N)
    (hb : ∀ i g, |v i g| ≤ C) (hP : 4 * ((N + 1 : ℕ) : ℝ) * C < P)
    (hs : update v δ P s = s) :
    IsDivisibleEF v s.allocation ∧ IsMatchingPO v s.allocation := by
  have h := fixed_point_welfare hn v δ P C s hδ hb hP hs
  exact fair_and_optimal_of_envy_fixed v s.allocation ρ δ s.weight s.rowPrice s.columnPrice
    hρ hδ hfloor h.1.1 h.2 (congrArg State.weight hs)

end FairDivision.FE.MixedManna.DivisibleMembership
