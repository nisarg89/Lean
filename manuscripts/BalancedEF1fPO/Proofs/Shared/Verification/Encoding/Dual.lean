import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.Integrality
import FairDivision.Computation.Optimization.Duality.BalancedStrongDuality
import FairDivision.Computation.Optimization.Duality.DualSlack
import FairDivision.Computation.Optimization.Duality.DualShift

/-! Welfare prices and row potentials for the common-interval polytope. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval

open FairDivision.Optimization

def intervalRhs (n m : ℕ) (lo hi : ℝ) : BalancedRow n m → ℝ
  | .inl (.inl _) => 1
  | .inl (.inr _) => -1
  | .inr (.inl _) => lo
  | .inr (.inr _) => -hi

def rowAllowance (lo hi potential : ℝ) : ℝ := lo*potential + (hi-lo)*max potential 0

def dualObjective {n m : ℕ} (lo hi : ℝ) (ξ : Fin n → ℝ) (p : Fin m → ℝ) : ℝ :=
  (∑ g, p g) + ∑ i, rowAllowance lo hi (ξ i)

def rowPenalty (lo hi size potential : ℝ) : ℝ :=
  (hi-size)*max potential 0 + (size-lo)*max (-potential) 0

theorem interval_standardFeasible_iff {n m : ℕ} (lo hi : ℝ) (x : Fin n × Fin m → ℝ) :
    ((∀ r, intervalRhs n m lo hi r ≤ ∑ j, balancedStandardA n m r j*x j) ∧ ∀ j, 0 ≤ x j) ↔
      FractionalFeasible lo hi (fun i g => x (i,g)) := by
  constructor
  · rintro ⟨hr,hx⟩
    refine ⟨fun i g => hx (i,g), fun g => ?_, fun i => ?_⟩
    · have l := hr (.inl (.inl g))
      have h := hr (.inl (.inr g))
      simp only [intervalRhs, balancedStandardA_colLower, balancedStandardA_colUpper] at l h
      linarith
    · have l := hr (.inr (.inl i))
      have h := hr (.inr (.inr i))
      simp only [intervalRhs, balancedStandardA_rowLower, balancedStandardA_rowUpper] at l h
      exact ⟨l, le_of_neg_le_neg h⟩
  · rintro ⟨hx,hc,hr⟩
    refine ⟨?_, fun (i,g) => hx i g⟩
    rintro ((g|g)|(i|i))
    · simp [intervalRhs, balancedStandardA_colLower, hc g]
    · simp [intervalRhs, balancedStandardA_colUpper, hc g]
    · simpa only [intervalRhs, balancedStandardA_rowLower] using (hr i).1
    · simpa only [intervalRhs, balancedStandardA_rowUpper] using neg_le_neg (hr i).2

theorem rowPenalty_nonnegative {lo hi s : ℝ} (hl : lo ≤ s) (hh : s ≤ hi) (ξ : ℝ) :
    0 ≤ rowPenalty lo hi s ξ :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hh) (le_max_right _ _))
    (mul_nonneg (sub_nonneg.mpr hl) (le_max_right _ _))

theorem integral_dual_gap {n m : ℕ} (lo hi : ℝ) (v : Fin n → Fin m → ℝ)
    (w ξ : Fin n → ℝ) (p : Fin m → ℝ) (A : Allocation n m) :
    dualObjective lo hi ξ p - weightedWelfare v w (integralFractional A) =
      ∑ i, ((∑ g ∈ bundle A i, edgeSlack v w ξ p i g) +
        rowPenalty lo hi (bundle A i).card (ξ i)) := by
  have hrow (s y : ℝ) : rowPenalty lo hi s y = rowAllowance lo hi y - s*y := by
    rcases le_total 0 y with hp | hn
    · simp only [rowPenalty, rowAllowance, max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
      ring
    · simp only [rowPenalty, rowAllowance, max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
      ring
  rw [Finset.sum_add_distrib, sum_edge_slack, dualObjective]
  simp_rw [hrow, Finset.sum_sub_distrib]
  ring

theorem exists_dual_at_integral_optimum {n m : ℕ} (hn : 0 < n)
    (lo hi : ℤ) (ha : Admissible n m lo hi) (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) :
    ∃ (A : Allocation n m) (ξ : Fin n → ℝ) (p : Fin m → ℝ), IntegralFeasible lo hi A ∧
      (∀ x, FractionalFeasible lo hi x → weightedWelfare v w x ≤
        weightedWelfare v w (integralFractional A)) ∧
      DualFeasible v w ξ p ∧ (lo = 0 → ∀ i, 0 ≤ ξ i) ∧
      dualObjective lo hi ξ p = weightedWelfare v w (integralFractional A) := by
  classical
  obtain ⟨A,hA,hmax⟩ := exists_integral_welfare_max hn lo hi ha v w
  let z (j : Fin n × Fin m) := integralFractional A j.1 j.2
  let W := weightedWelfare v w (integralFractional A)
  have hz := (interval_standardFeasible_iff lo hi z).mpr
    ((integralFractional_feasible_iff lo hi A).mpr hA)
  have hb (x : Fin n × Fin m → ℝ)
      (hr : ∀ i, intervalRhs n m lo hi i ≤ ∑ j, balancedStandardA n m i j * x j)
      (hx : ∀ j, 0 ≤ x j) : -W ≤ ∑ j, balancedStandardC v w j*x j := by
    rw [balancedStandard_cost_eq_neg_welfare]
    exact neg_le_neg (hmax _ ((interval_standardFeasible_iff lo hi x).mp ⟨hr,hx⟩))
  obtain ⟨u,hu,hcol,hval⟩ := lp_strong_duality_finite (balancedStandardA n m)
    (intervalRhs n m lo hi) (balancedStandardC v w) (-W) ⟨z,hz⟩ hb
  let ξ := potentialOfMultiplier u
  let p := priceOfMultiplier u
  have hd : DualFeasible v w ξ p := manuscript_dual_feasible_of_standard v w u hcol
  have hwidth : 0 ≤ (hi : ℝ) - lo := by
    have i : Fin n := ⟨0,hn⟩
    exact sub_nonneg.mpr (by exact_mod_cast (hA i).1.trans (hA i).2)
  have hrow (i : Fin n) : rowAllowance lo hi (ξ i) ≤
      (hi : ℝ)*u (.inr (.inr i)) - lo*u (.inr (.inl i)) := by
    have hpos := mul_le_mul_of_nonneg_left (potential_posPart_le_upper u hu i) hwidth
    change (lo : ℝ) * potentialOfMultiplier u i +
      ((hi : ℝ)-lo)*max (potentialOfMultiplier u i) 0 ≤ _
    unfold potentialOfMultiplier at hpos ⊢
    linarith
  have hstd : -(∑ row, u row*intervalRhs n m lo hi row) =
      (∑ g, p g) + ∑ i, ((hi : ℝ)*u (.inr (.inr i)) - lo*u (.inr (.inl i))) := by
    simp only [p,priceOfMultiplier,Fintype.sum_sum_type,intervalRhs,mul_one,mul_neg,
      Finset.sum_neg_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
    ring
  have hdual : dualObjective lo hi ξ p ≤ W := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
    unfold dualObjective
    linarith only [h,hstd,hval]
  let ξ' (i : Fin n) := if lo = 0 then max (ξ i) 0 else ξ i
  have hξ (i) : ξ i ≤ ξ' i := by by_cases hz : lo = 0 <;> simp [ξ',hz]
  have hd' : DualFeasible v w ξ' p := fun i g => (hd i g).trans (add_le_add (hξ i) (le_refl (p g)))
  have hobj : dualObjective lo hi ξ' p = dualObjective lo hi ξ p := by
    by_cases h : lo = 0
    · subst lo
      simp [dualObjective,rowAllowance,ξ']
    · simp [ξ',h]
  refine ⟨A,ξ',p,hA,hmax,hd',fun h i => by simp [ξ',h],le_antisymm (hobj.trans_le hdual) ?_⟩
  apply sub_nonneg.mp
  rw [integral_dual_gap]
  apply Finset.sum_nonneg
  intro i _
  apply add_nonneg (Finset.sum_nonneg (fun g _ => edgeSlack_nonneg _ _ _ _ hd' i g))
  exact rowPenalty_nonnegative (by exact_mod_cast (hA i).1) (by exact_mod_cast (hA i).2) _


/-- Zero welfare gap forces every used edge tight and each row charge zero. -/
theorem integral_complementary_slackness {n m : ℕ} (lo hi : ℤ)
    (v : Fin n → Fin m → ℝ) (w ξ : Fin n → ℝ) (p : Fin m → ℝ) (A : Allocation n m)
    (hA : IntegralFeasible lo hi A) (hd : DualFeasible v w ξ p)
    (he : dualObjective lo hi ξ p = weightedWelfare v w (integralFractional A)) :
    (∀ i g, g ∈ bundle A i → ξ i + p g = w i * v i g) ∧
      ∀ i, rowPenalty lo hi (bundle A i).card (ξ i) = 0 := by
  have hrow (i : Fin n) : 0 ≤ rowPenalty lo hi (bundle A i).card (ξ i) :=
    rowPenalty_nonnegative (by exact_mod_cast (hA i).1) (by exact_mod_cast (hA i).2) _
  have hedge (i : Fin n) : 0 ≤ ∑ g ∈ bundle A i, edgeSlack v w ξ p i g :=
    Finset.sum_nonneg (fun g _ => edgeSlack_nonneg _ _ _ _ hd i g)
  have h := integral_dual_gap (lo : ℝ) (hi : ℝ) v w ξ p A
  rw [he, sub_self] at h
  have each (i) := Finset.single_le_sum (s := Finset.univ)
    (fun j _ => add_nonneg (hedge j) (hrow j)) (Finset.mem_univ i)
  constructor
  · intro i g hg
    have hbound := (each i).trans_eq h.symm
    have helem := Finset.single_le_sum (s := bundle A i)
      (fun t _ => edgeSlack_nonneg _ _ _ _ hd i t) hg
    have h0 : edgeSlack v w ξ p i g = 0 := by
      linarith only [hbound,hrow i,helem,edgeSlack_nonneg _ _ _ _ hd i g]
    exact sub_eq_zero.mp h0
  · intro i
    have hbound := (each i).trans_eq h.symm
    linarith only [hbound,hrow i,hedge i]

/-- Move a finite list's smallest enclosing interval just far enough to
contain zero. The shift never crosses zero in any coordinate. -/
theorem exists_gauge {n : ℕ} (hn : 0 < n) (ξ : Fin n → ℝ) (d : ℝ)
    (h : ∀ i j, ξ i - ξ j ≤ d) :
    ∃ c, (∀ i, |ξ i - c| ≤ d) ∧
      (∀ i, 0 ≤ ξ i → 0 ≤ ξ i - c) ∧ (∀ i, ξ i ≤ 0 → ξ i - c ≤ 0) := by
  classical
  let a : Fin n := ⟨0,hn⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨a,Finset.mem_univ _⟩
  obtain ⟨l,_,hl⟩ := Finset.univ.exists_min_image ξ hne
  obtain ⟨u,_,hu⟩ := Finset.univ.exists_max_image ξ hne
  have hlo (i : Fin n) := hl i (Finset.mem_univ _)
  have hhi (i : Fin n) := hu i (Finset.mem_univ _)
  by_cases hpos : 0 ≤ ξ l
  · refine ⟨ξ l,fun i => ?_,fun i _ => by linarith only [hlo i],fun i hh => by linarith⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (hlo i))]
    exact h i l
  by_cases hneg : ξ u ≤ 0
  · refine ⟨ξ u,fun i => ?_,fun i hh => by linarith,fun i _ => by linarith only [hhi i]⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (hhi i))]
    linarith only [h u i]
  refine ⟨0,fun i => ?_,fun i hh => by simpa,fun i hh => by simpa⟩
  rw [sub_zero, abs_le]
  constructor <;> linarith only [h i l,h u i,hpos,hneg]

/-- Bounded prices for all nonnegative admissible lower quotas and positive
upper quotas. Saturated margins need no separate normalization in this proof. -/
theorem exists_bounded_dual {n m : ℕ} (hn : 0 < n) (lo hi : ℤ)
    (hl : 0 ≤ lo) (hh : 0 < hi) (ha : Admissible n m lo hi)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) (V : ℝ) (hV : 0 ≤ V)
    (hv : ∀ i g, |w i * v i g| ≤ V) :
    ∃ (A : Allocation n m) (ξ : Fin n → ℝ) (p : Fin m → ℝ), IntegralFeasible lo hi A ∧
      (∀ x, FractionalFeasible lo hi x → weightedWelfare v w x ≤ weightedWelfare v w (integralFractional A)) ∧
      DualFeasible v w ξ p ∧ (lo = 0 → ∀ i, 0 ≤ ξ i) ∧
      dualObjective lo hi ξ p = weightedWelfare v w (integralFractional A) ∧
      (∀ i, |ξ i| ≤ 2*V) ∧ (∀ g, |p g| ≤ 3*V) := by
  classical
  obtain ⟨A,ξ,p,hA,hmax,hd,hlo,hEq⟩ := exists_dual_at_integral_optimum hn lo hi ha v w
  obtain ⟨ht,hr⟩ := integral_complementary_slackness lo hi v w ξ p A hA hd hEq
  have hdiam (i j) : ξ i - ξ j ≤ 2*V := by
    by_cases hnA : (bundle A i).Nonempty
    · obtain ⟨g,hg⟩ := hnA
      linarith only [ht i g hg, hd j g, (abs_le.mp (hv i g)).2, (abs_le.mp (hv j g)).1]
    · have hc : (bundle A i).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnA)
      have hz : lo = 0 := by have hi := (hA i).1; omega
      have hξi := hlo hz i
      have hprod : (hi : ℝ) * ξ i = 0 := by
        simpa [rowPenalty,hc,hz,max_eq_left hξi] using hr i
      have hhi : (hi : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
      have he := (mul_eq_zero.mp hprod).resolve_left hhi
      linarith only [he,hlo hz j,hV]
  obtain ⟨c,hbound,hpos,hneg⟩ := exists_gauge hn ξ (2*V) hdiam
  let y := shiftedPotential ξ c
  let q := shiftedPrice p c
  have ht' := shiftedTight v w ξ p c A ht
  have hrow' (i : Fin n) : rowPenalty lo hi (bundle A i).card (y i) = 0 := by
    have hrs := hr i
    rcases lt_trichotomy (y i) 0 with h|h|h
    · have h0 : ξ i < 0 := lt_of_not_ge fun hh => h.not_ge (hpos i hh)
      have hsize : ((bundle A i).card : ℝ) - lo = 0 := by
        have hmul : (((bundle A i).card : ℝ)-lo) * (-ξ i) = 0 := by
          simpa [rowPenalty, max_eq_right h0.le, max_eq_left (neg_nonneg.mpr h0.le)] using hrs
        exact (mul_eq_zero.mp hmul).resolve_right (neg_ne_zero.mpr h0.ne)
      simp [rowPenalty,max_eq_right h.le,hsize]
    · simp [rowPenalty,h]
    · have h0 : 0 < ξ i := lt_of_not_ge fun hh => h.not_ge (hneg i hh)
      have hsize : (hi : ℝ) - (bundle A i).card = 0 := by
        have hmul : ((hi : ℝ) - (bundle A i).card) * ξ i = 0 := by
          simpa [rowPenalty, max_eq_left h0.le, max_eq_right (neg_nonpos.mpr h0.le)] using hrs
        exact (mul_eq_zero.mp hmul).resolve_right h0.ne'
      simp [rowPenalty,max_eq_right (neg_nonpos.mpr h.le),hsize]
  have he' : dualObjective lo hi y q = weightedWelfare v w (integralFractional A) := by
    apply sub_eq_zero.mp
    rw [integral_dual_gap]
    apply Finset.sum_eq_zero
    intro i _
    rw [hrow',add_zero]
    exact Finset.sum_eq_zero fun g hg => sub_eq_zero.mpr (ht' i g hg)
  refine ⟨A,y,q,hA,hmax,shiftedDualFeasible _ _ _ _ _ hd,fun hz i => hpos i (hlo hz i),
    he',hbound,fun g => ?_⟩
  have howner := ht' (A g) g (by simp [bundle])
  have hxi := abs_le.mp (hbound (A g))
  have hval := abs_le.mp (hv (A g) g)
  apply abs_le.mpr
  change -(3*V) ≤ p g + c ∧ p g + c ≤ 3*V
  dsimp [shiftedPotential,shiftedPrice] at howner
  constructor <;> linarith

end FairDivision.FE.MixedManna.Interval
