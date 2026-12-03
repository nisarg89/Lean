import FairDivision.Cake.RobertsonWebb
import FairDivision.Cake.Protocol.QueryCounts
import FairDivision.Cake.Algorithms.EvenPaz
import FairDivision.Cake.Algorithms.Combine
import FairDivision.Cake.Geometry.ConnectedGeometry
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Measure.Sum

/-! Repeating a positive-cost interval and translating a connected division back. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Copies

open Set MeasureTheory
open scoped ENNReal

/-- The unnormalized coordinate is measured in units of a single copy. -/
abbrev fractionalPart (x : ℝ) : ℝ := Int.fract x

/-- The cumulative mass increases by one across each complete copy. -/
def repeatedCDF (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (⌊x⌋ : ℤ) + F (fractionalPart x)

theorem repeatedCDF_add_int (F : ℝ → ℝ) (x : ℝ) (j : ℤ) :
    repeatedCDF F (x + j) = repeatedCDF F x + j := by
  simp [repeatedCDF, Int.floor_add_intCast, Int.fract_add_intCast, add_right_comm]

theorem repeatedCDF_mono {F : ℝ → ℝ} (hF : MonotoneOn F (Icc 0 1))
    (h0 : F 0 = 0) (h1 : F 1 = 1) :
    Monotone (repeatedCDF F) := by
  intro a b hab
  have hfa : fractionalPart a ∈ Icc 0 1 :=
    ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩
  have hfb : fractionalPart b ∈ Icc 0 1 :=
    ⟨Int.fract_nonneg b, (Int.fract_lt_one b).le⟩
  rcases (Int.floor_mono hab).eq_or_lt with he | hl
  · unfold repeatedCDF
    exact add_le_add (by rw [he]) (hF hfa hfb (by simp only [Int.fract, he]; gcongr))
  · have hfloor : (⌊a⌋ : ℝ) + 1 ≤ (⌊b⌋ : ℝ) := by
      exact_mod_cast (by omega : ⌊a⌋ + 1 ≤ ⌊b⌋)
    have hleft := hF hfa (right_mem_Icc.mpr zero_le_one) hfa.2
    have hright := hF (left_mem_Icc.mpr zero_le_one) hfb hfb.1
    rw [h1] at hleft
    rw [h0] at hright
    unfold repeatedCDF
    linarith

private theorem repeatedCDF_on_unit {F : ℝ → ℝ} (h0 : F 0 = 0) (h1 : F 1 = 1)
    {x : ℝ} (hx : x ∈ Icc 0 1) : repeatedCDF F x = F x := by
  rcases hx.2.eq_or_lt with rfl | h
  · simp [repeatedCDF, h0, h1]
  · have hf := Int.floor_eq_zero_iff.mpr ⟨hx.1, h⟩
    simp [repeatedCDF, Int.fract, hf]

/-- The running maximum from the manuscript, clipped to the unit interval. -/
def clippedBoundary {m : ℕ} (t : Fin (m + 1) → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
      min 1 (max (clippedBoundary t j)
        (if h : j + 1 < m + 1 then (j + 1 : ℕ) - t ⟨j + 1, h⟩ else 0))

theorem clippedBoundary_bounds {m : ℕ} (t : Fin (m + 1) → ℝ) (j : ℕ) :
    0 ≤ clippedBoundary t j ∧ clippedBoundary t j ≤ 1 := by
  induction j with
  | zero => simp [clippedBoundary]
  | succ j ih =>
    rw [clippedBoundary]
    exact ⟨le_min zero_le_one (ih.1.trans (le_max_left _ _)), min_le_left _ _⟩

private theorem clippedBoundary_ge {m : ℕ} (t : Fin (m + 1) → ℝ) (hzero : t 0 = 0)
    (j : Fin (m + 1)) :
    min 1 ((j.val : ℝ) - t j) ≤ clippedBoundary t j.val := by
  rcases j with ⟨j, hj⟩
  cases j with
  | zero =>
    rw [show (⟨0, hj⟩ : Fin (m + 1)) = 0 from Fin.ext (by simp)]
    simp [hzero, clippedBoundary]
  | succ j =>
    rw [clippedBoundary, dite_eq_left hj]
    exact min_le_min_left _ (le_max_right _ _)

theorem clippedBoundary_step {m : ℕ} (t : Fin (m + 1) → ℝ) (hzero : t 0 = 0)
    (j : Fin m) :
    let previous := clippedBoundary t j.val
    let next := clippedBoundary t (j.val + 1)
    0 ≤ previous ∧ previous ≤ next ∧ next ≤ 1 ∧
    (previous < next →
      t j.succ - t j.castSucc < 1 ∧
      t j.succ - j.val ≤ 1 - next ∧ 1 - previous ≤ t j.castSucc + 1 - j.val) := by
  dsimp only
  obtain ⟨hprev, hpone⟩ := clippedBoundary_bounds t j.val
  obtain ⟨_, hnone⟩ := clippedBoundary_bounds t (j.val + 1)
  have hstep : clippedBoundary t (j.val + 1) =
      min 1 (max (clippedBoundary t j.val) ((j.val : ℝ) + 1 - t j.succ)) := by
    rw [clippedBoundary, dite_eq_left (by omega : j.val + 1 < m + 1), Nat.cast_add, Nat.cast_one]
    rfl
  refine ⟨hprev, ?_, hnone, ?_⟩
  · rw [hstep]
    exact le_min hpone (le_max_left _ _)
  intro hstrict
  have hprev_lt_one := hstrict.trans_le hnone
  have hlast := clippedBoundary_ge t hzero j.castSucc
  change min 1 ((j.val : ℝ) - t j.castSucc) ≤ clippedBoundary t j.val at hlast
  have hleft : (j.val : ℝ) - t j.castSucc ≤ clippedBoundary t j.val :=
    (min_le_iff.mp hlast).resolve_left (not_le.mpr hprev_lt_one)
  have hnext : clippedBoundary t (j.val + 1) ≤ (j.val : ℝ) + 1 - t j.succ := by
    rw [hstep]
    have hcandidate : clippedBoundary t j.val ≤ (j.val : ℝ) + 1 - t j.succ := by
      by_contra! hc
      rw [hstep, max_eq_left hc.le] at hstrict
      exact (not_lt_of_ge (min_le_right _ _)) hstrict
    rw [max_eq_right hcandidate]
    exact min_le_right _ _
  exact ⟨by linarith, by linarith, by linarith⟩

theorem clippedBoundary_last {m : ℕ} (hm : 1 ≤ m) (t : Fin (m + 1) → ℝ)
    (h : t (Fin.last m) = (m : ℝ) - 1) : clippedBoundary t m = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [clippedBoundary, dite_eq_left (Nat.lt_succ_self _)]
  have hlast : (⟨k + 1, Nat.lt_succ_self _⟩ : Fin (k + 1 + 1)) = Fin.last (k + 1) := rfl
  rw [hlast, h]
  simp

/-- At a strict increase the new physical interval is contained in the
periodic complement of this agent's virtual interval, so its cost plus the
virtual interval's unnormalized mass is at most one. -/
theorem physical_cost_add_virtual_le_one {m : ℕ} (t : Fin (m + 1) → ℝ)
    (hzero : t 0 = 0) (j : Fin m) {F : ℝ → ℝ} (hF : MonotoneOn F (Icc 0 1))
    (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hstrict : clippedBoundary t j.val < clippedBoundary t (j.val + 1)) :
    F (1 - clippedBoundary t j.val) - F (1 - clippedBoundary t (j.val + 1)) +
      (repeatedCDF F (t j.succ) - repeatedCDF F (t j.castSucc)) ≤ 1 := by
  obtain ⟨hprev, hmono, hnext, hstep⟩ := clippedBoundary_step t hzero j
  obtain ⟨_, hleft, hright⟩ := hstep hstrict
  let a := 1 - clippedBoundary t (j.val + 1)
  let b := 1 - clippedBoundary t j.val
  have ha : a ∈ Icc 0 1 := ⟨sub_nonneg.mpr hnext, sub_le_self _ (hprev.trans hmono)⟩
  have hb : b ∈ Icc 0 1 := ⟨sub_nonneg.mpr (hmono.trans hnext), sub_le_self _ hprev⟩
  have hG := repeatedCDF_mono hF h0 h1
  have hL : repeatedCDF F (t j.succ) ≤ repeatedCDF F (a + j.val) := hG (by dsimp [a]; linarith)
  have hR : repeatedCDF F (b + j.val) ≤ repeatedCDF F (t j.castSucc + 1) :=
    hG (by dsimp [b]; linarith)
  have hT (x : ℝ) (hx : x ∈ Icc 0 1) :
      repeatedCDF F (x + j.val) = F x + j.val := by
    simpa [repeatedCDF_on_unit h0 h1 hx] using repeatedCDF_add_int F x (j.val : ℤ)
  rw [hT a ha] at hL
  rw [hT b hb] at hR
  rw [show repeatedCDF F (t j.castSucc + 1) = repeatedCDF F (t j.castSucc) + 1 from
    by simpa using repeatedCDF_add_int F (t j.castSucc) 1] at hR
  change F b - F a + _ ≤ _
  linarith

private def blockMap {r : ℕ} (j : Fin r) (x : ℝ) : ℝ := ((j.val : ℝ) + x) / r

private theorem blockMap_measurable {r : ℕ} (j : Fin r) : Measurable (blockMap j) :=
  (continuous_const.add continuous_id |>.div_const _).measurable

private theorem blockMap_injective {r : ℕ} (j : Fin r) : Function.Injective (blockMap j) := by
  intro a b h
  have hr : (r : ℝ) ≠ 0 := by
    exact_mod_cast (by have := j.isLt; omega : r ≠ 0)
  unfold blockMap at h
  field_simp at h
  linarith

private theorem blockMap_mem_unit {r : ℕ} (j : Fin r) {x : ℝ} (hx : x ∈ Icc 0 1) :
    blockMap j x ∈ Icc 0 1 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (by have := j.isLt; omega : 0 < r)
  have hj : (j.val : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
  change 0 ≤ ((j.val : ℝ) + x) / r ∧ ((j.val : ℝ) + x) / r ≤ 1
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hx.1) hr.le,
    (div_le_one hr).2 (by linarith [hx.2])⟩

private def blockMeasure (v : Valuation) {r : ℕ} (j : Fin r) : Measure ℝ :=
  v.measure.map (blockMap j)

private theorem blockMeasure_univ (v : Valuation) {r : ℕ} (j : Fin r) :
    blockMeasure v j univ = 1 := by
  rw [blockMeasure, Measure.map_apply (blockMap_measurable j) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private theorem blockMeasure_unit (v : Valuation) {r : ℕ} (j : Fin r) :
    blockMeasure v j (Icc 0 1) = 1 := by
  rw [blockMeasure, Measure.map_apply (blockMap_measurable j) measurableSet_Icc]
  refine le_antisymm ?_ ?_
  · exact (measure_mono (subset_univ _)).trans_eq (measure_univ)
  · rw [← v.full]
    exact measure_mono (fun x hx => blockMap_mem_unit j hx)

private theorem blockMeasure_singleton (v : Valuation) {r : ℕ} (j : Fin r) (x : ℝ) :
    blockMeasure v j {x} = 0 := by
  rw [blockMeasure, Measure.map_apply (blockMap_measurable j) (measurableSet_singleton x)]
  exact (Set.subsingleton_singleton.preimage (blockMap_injective j)).measure_zero _

/-- An equal mixture of r affine copies of the physical valuation. -/
def repeatedMeasure (v : Valuation) (r : ℕ) : Measure ℝ :=
  (r : ℝ≥0∞)⁻¹ • Measure.sum (fun j : Fin r => blockMeasure v j)

private theorem repeatedMeasure_univ (v : Valuation) {r : ℕ} (hr : 0 < r) :
    repeatedMeasure v r univ = 1 := by
  rw [repeatedMeasure, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [blockMeasure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  exact ENNReal.inv_mul_cancel (by simpa using hr.ne') (ENNReal.natCast_ne_top r)

private theorem repeatedMeasure_unit (v : Valuation) {r : ℕ} (hr : 0 < r) :
    repeatedMeasure v r (Icc 0 1) = 1 := by
  rw [repeatedMeasure, Measure.smul_apply, Measure.sum_apply _ measurableSet_Icc, tsum_fintype]
  simp only [blockMeasure_unit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  exact ENNReal.inv_mul_cancel (by simpa using hr.ne') (ENNReal.natCast_ne_top r)

private theorem repeatedMeasure_atomless (v : Valuation) (r : ℕ) :
    NullSingletonClass (repeatedMeasure v r) := by
  constructor
  intro x
  rw [repeatedMeasure, Measure.smul_apply, Measure.sum_apply _ (measurableSet_singleton x)]
  simp [blockMeasure_singleton]

def repeatedValuation (v : Valuation) (r : ℕ) (hr : 0 < r) : Valuation :=
  Valuation.ofRealMeasure (repeatedMeasure v r) ⟨repeatedMeasure_univ v hr⟩
    (repeatedMeasure_atomless v r) (repeatedMeasure_unit v hr)

private theorem blockPrefix (v : Valuation) {r : ℕ} (j : Fin r) (t : ℝ) :
    blockMeasure v j (Icc 0 (t/r)) = v.measure (Icc 0 (min 1 (t-j.val))) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (by have := j.isLt; omega : 0 < r)
  have hrestrict : v.measure.restrict (Icc 0 1) = v.measure :=
    Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 v.full)
  rw [blockMeasure, Measure.map_apply (blockMap_measurable j) measurableSet_Icc, ← hrestrict]
  rw [Measure.restrict_apply ((blockMap_measurable j) measurableSet_Icc),
    Measure.restrict_apply measurableSet_Icc]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, blockMap,
    le_div_iff₀ hr, div_mul_cancel₀ _ hr.ne', le_min_iff, zero_mul]
  constructor
  · rintro ⟨⟨_, hxd⟩, h₀, h₁⟩
    exact ⟨⟨h₀, h₁, by linarith⟩, h₀, h₁⟩
  · rintro ⟨⟨h₀, h₁, hxd⟩, _, _⟩
    exact ⟨⟨add_nonneg (Nat.cast_nonneg _) h₀, by linarith⟩, h₀, h₁⟩

/-- An evaluation of the virtual prefix consists of its whole-copy masses
and one physical prefix mass. -/
theorem repeatedValuation_prefix (v : Valuation) {r : ℕ} (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Icc 0 (r : ℝ)) :
    (repeatedValuation v r hr).value 0 (t/r) = repeatedCDF (v.value 0) t / r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  rcases ht.2.eq_or_lt with heq | hlt
  · rw [heq, div_self hrR.ne', Valuation.value_cake]
    simp [repeatedCDF, div_self hrR.ne']
  let k : Fin r := ⟨⌊t⌋₊, (Nat.floor_lt ht.1).mpr hlt⟩
  have hcast : (k.val : ℝ) = (⌊t⌋ : ℤ) := natCast_floor_eq_intCast_floor ht.1
  have hfloor : (k.val : ℝ) ≤ t := Nat.floor_le ht.1
  have hceil : t < (k.val : ℝ) + 1 := by simpa [hcast] using Int.lt_floor_add_one t
  have hblock (j : Fin r) :
      (blockMeasure v j (Icc 0 (t/r))).toReal =
        (if j < k then (1 : ℝ) else 0) +
        (if j = k then v.value 0 (fractionalPart t) else 0) := by
    rw [blockPrefix]
    rcases lt_trichotomy j k with hj | rfl | hj
    · have hj' : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hj
      have hbound : 1 ≤ t - j.val := by linarith
      simp [min_eq_left hbound, v.full, hj, hj.ne]
    · have he : t - (k.val : ℝ) = fractionalPart t := by rw [hcast]; rfl
      rw [he, min_eq_right (Int.fract_lt_one t).le]
      simp only [lt_irrefl, ite_false, ite_eq_left rfl, zero_add]
      rfl
    · have hj' : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hj
      have hneg : t - (j.val : ℝ) < 0 := by linarith
      have hEmpty : Icc 0 (min 1 (t-j.val)) = ∅ := Icc_eq_empty (not_le.mpr (min_lt_of_right_lt hneg))
      simp [hEmpty, hj.not_gt, hj.ne']
  have hfinite (j : Fin r) : blockMeasure v j (Icc 0 (t/r)) ≠ ∞ :=
    ne_of_lt ((measure_mono (subset_univ _)).trans_lt (by rw [blockMeasure_univ]; simp))
  have hsum (j : Fin r) : j ∈ (Finset.univ.filter (· < k)) ↔ j ∈ Finset.Iio k := by simp
  have hIio : (Finset.univ.filter (· < k)) = Finset.Iio k := Finset.ext hsum
  have hreal :
      ∑ j : Fin r, (blockMeasure v j (Icc 0 (t/r))).toReal = k.val + v.value 0 (fractionalPart t) := by
    simp_rw [hblock]
    rw [Finset.sum_add_distrib, Finset.sum_ite, hIio]
    simp [Fin.card_Iio]
  unfold Valuation.value repeatedValuation
  rw [Valuation.measure_ofRealMeasure]
  simp only [repeatedMeasure, Measure.real, Measure.smul_apply,
    Measure.sum_apply _ measurableSet_Icc, tsum_fintype, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (fun j _ => hfinite j)]
  change (r : ℝ)⁻¹ * (∑ j : Fin r, (blockMeasure v j (Icc 0 (t/r))).toReal) = _
  rw [hreal, repeatedCDF, hcast]
  unfold Valuation.value
  simp only [Measure.real]
  ring

theorem repeatedValuation_span (v : Valuation) {r : ℕ} (hr : 0 < r)
    (a b : Point) (hab : a ≤ b) :
    (repeatedValuation v r hr).value a b =
      (repeatedCDF (v.value 0) ((r : ℝ)*b) -
       repeatedCDF (v.value 0) ((r : ℝ)*a)) / r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hb (x : Point) : (r : ℝ)*(x : ℝ) ∈ Icc 0 (r : ℝ) :=
    ⟨mul_nonneg hrR.le x.2.1, (mul_le_of_le_one_right hrR.le x.2.2)⟩
  have H (x : Point) :
      (repeatedValuation v r hr).value 0 x =
        repeatedCDF (v.value 0) ((r : ℝ)*x) / r := by
    simpa [mul_comm, mul_div_cancel_right₀ _ hrR.ne'] using repeatedValuation_prefix v hr (hb x)
  have hsum := (repeatedValuation v r hr).value_add a.2.1 hab
  rw [H a, H b] at hsum
  rw [sub_div]
  linarith

def projectPoint (r : ℕ) (x : Point) : Point :=
  ⟨fractionalPart ((r : ℝ)*(x : ℝ)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

private theorem clippedBoundary_mono {m : ℕ} (t : Fin (m+1) → ℝ) :
    Monotone (clippedBoundary t) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [clippedBoundary]
  exact le_min (clippedBoundary_bounds t j).2 (le_max_left _ _)

private theorem clippedBoundary_source {m : ℕ} (t : Fin (m+1) → ℝ) (j : ℕ)
    (hpos : 0 < clippedBoundary t j) (hlt : clippedBoundary t j < 1) :
    ∃ i : Fin (m+1), 0 < i.val ∧ i.val ≤ j ∧ clippedBoundary t j = (i.val : ℝ) - t i := by
  induction j with
  | zero => simp [clippedBoundary] at hpos
  | succ j ih =>
    let now : ℝ := if hi : j+1 < m+1 then (j+1 : ℕ) - t ⟨j+1,hi⟩ else 0
    have hEq : clippedBoundary t (j+1) = max (clippedBoundary t j) now := by
      have hEq' : clippedBoundary t (j+1) = min 1 (max (clippedBoundary t j) now) := rfl
      rw [hEq'] at hlt ⊢
      have h : max (clippedBoundary t j) now ≤ 1 := by
        by_contra! hh
        rw [min_eq_left hh.le] at hlt
        exact hlt.false
      rw [min_eq_right h]
    by_cases hold : now ≤ clippedBoundary t j
    · rw [hEq, max_eq_left hold] at hpos hlt ⊢
      obtain ⟨i, hip, hij, hi⟩ := ih hpos hlt
      exact ⟨i, hip, by omega, hi⟩
    · rw [hEq, max_eq_right (le_of_not_ge hold)] at hpos ⊢
      by_cases hi : j+1 < m+1
      · exact ⟨⟨j+1,hi⟩, by simp, le_rfl, by simp [now, hi]⟩
      · simp [now, hi] at hpos

def boundaryCoordinate {n : ℕ} (A : ConnectedGeometry.OrderedPartition n)
    (j : Fin (n+1)) : ℝ :=
  ((n-1 : ℕ) : ℝ)*A.boundary j

def physicalBoundary {n : ℕ} (A : ConnectedGeometry.OrderedPartition n) (j : ℕ) : Point :=
  ⟨1-clippedBoundary (boundaryCoordinate A) j,
    sub_nonneg.mpr (clippedBoundary_bounds _ _).2,
    sub_le_self _ (clippedBoundary_bounds _ _).1⟩

private theorem physicalBoundary_antitone {n : ℕ} (A : ConnectedGeometry.OrderedPartition n) :
    Antitone (physicalBoundary A) := by
  intro a b hab
  exact sub_le_sub_left (clippedBoundary_mono (boundaryCoordinate A) hab) _

def physicalDivision {n : ℕ} (A : ConnectedGeometry.OrderedPartition n) : Division n :=
  ⟨n, fun j => (
    let lo := physicalBoundary A (j.val+1)
    let hi := physicalBoundary A j.val
    (A.order j, lo, hi, decide (lo = 0 ∧ lo < hi), true))⟩

private theorem physicalDivision_mem_pos {n : ℕ} (A : ConnectedGeometry.OrderedPartition n)
    (j : Fin n) {x : Point} (hx : (0 : ℝ) < x) :
    x ∈ ((physicalDivision A).2 j).2.points ↔
      physicalBoundary A (j.val+1) < x ∧ x ≤ physicalBoundary A j.val := by
  have hx' : (0 : Point) < x := hx
  change (if decide (physicalBoundary A (j.val+1) = 0 ∧
      physicalBoundary A (j.val+1) < physicalBoundary A j.val) then
    physicalBoundary A (j.val+1) ≤ x else physicalBoundary A (j.val+1) < x) ∧
    x ≤ physicalBoundary A j.val ↔ _
  by_cases h : physicalBoundary A (j.val+1) = 0 ∧
      physicalBoundary A (j.val+1) < physicalBoundary A j.val
  · rw [if_pos (decide_eq_true h), h.1]
    simp [hx', hx'.le]
  · simp [h]

private theorem physicalDivision_mem_zero {n : ℕ} (A : ConnectedGeometry.OrderedPartition n)
    (j : Fin n) :
    (0 : Point) ∈ ((physicalDivision A).2 j).2.points ↔
      physicalBoundary A (j.val+1) = 0 ∧ (0 : Point) < physicalBoundary A j.val := by
  change (if decide (physicalBoundary A (j.val+1) = 0 ∧
      physicalBoundary A (j.val+1) < physicalBoundary A j.val) then
    physicalBoundary A (j.val+1) ≤ 0 else physicalBoundary A (j.val+1) < 0) ∧
      (if true then (0 : Point) ≤ physicalBoundary A j.val else 0 < physicalBoundary A j.val) ↔ _
  by_cases h : physicalBoundary A (j.val+1) = 0 ∧
      physicalBoundary A (j.val+1) < physicalBoundary A j.val
  · have he := h.1
    simp [h, he, h.2, show (0 : Point) ≤ physicalBoundary A j.val from (physicalBoundary A j.val).2.1]
  · have hn : ¬(physicalBoundary A (j.val+1) = 0 ∧ (0 : Point) < physicalBoundary A j.val) :=
      fun he => h ⟨he.1, he.1.symm ▸ he.2⟩
    have h0 : ¬(physicalBoundary A (j.val+1) < (0 : Point)) :=
      not_lt_of_ge (physicalBoundary A (j.val+1)).2.1
    simp [h, hn, h0]

private theorem physicalBoundary_zero {n : ℕ} (A : ConnectedGeometry.OrderedPartition n) :
    physicalBoundary A 0 = 1 := by
  apply Subtype.ext
  simp [physicalBoundary, clippedBoundary]

private theorem physicalBoundary_last {n : ℕ} (hn : 1 ≤ n)
    (A : ConnectedGeometry.OrderedPartition n) : physicalBoundary A n = 0 := by
  have hEnd : boundaryCoordinate A (Fin.last n) = n - 1 := by
    unfold boundaryCoordinate
    rw [A.last]
    simp [Nat.cast_sub hn]
  apply Subtype.ext
  simp [physicalBoundary, clippedBoundary_last hn (boundaryCoordinate A) hEnd]

theorem physicalDivision_complete {n : ℕ} (hn : 1 ≤ n) (A : ConnectedGeometry.OrderedPartition n) :
    (physicalDivision A).Complete := by
  classical
  intro x
  have ha := physicalBoundary_antitone A
  let last : Fin n := ⟨n-1, by omega⟩
  have hlast : physicalBoundary A (last.val+1) = 0 := by
    simp only [last, Nat.sub_add_cancel hn]
    exact physicalBoundary_last hn A
  by_cases hpos : (0 : Point) < x
  · let good := (Finset.univ : Finset (Fin n)).filter fun j => physicalBoundary A (j.val+1) < x
    have hgood : good.Nonempty := ⟨last, by simp [good, hlast, hpos]⟩
    let j := good.min' hgood
    have hj : physicalBoundary A (j.val+1) < x := by
      have H : j ∈ good := Finset.min'_mem good hgood
      simpa [good] using H
    have hupper : x ≤ physicalBoundary A j.val := by
      by_cases hj0 : j.val = 0
      · rw [hj0, physicalBoundary_zero]
        exact x.2.2
      · let prev : Fin n := ⟨j.val-1, by have := j.isLt; omega⟩
        by_contra! hp
        have hp' : physicalBoundary A (prev.val+1) < x := by
          have hv : prev.val+1 = j.val := by dsimp [prev]; omega
          rwa [hv]
        have hm : prev ∈ good := by simp [good, hp']
        have H : j ≤ prev := Finset.min'_le good _ hm
        change j.val ≤ j.val-1 at H
        omega
    refine ⟨j, (physicalDivision_mem_pos A j hpos).2 ⟨hj, hupper⟩, ?_⟩
    intro i hi
    obtain ⟨hil, hir⟩ := (physicalDivision_mem_pos A i hpos).1 hi
    have hji : j ≤ i := Finset.min'_le good _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil⟩)
    by_contra hne
    have hji' : j.val+1 ≤ i.val := by exact lt_of_le_of_ne hji (Ne.symm hne)
    exact (not_le_of_gt hj) (hir.trans (ha hji'))
  · have hx : x = 0 := le_antisymm (le_of_not_gt hpos) x.2.1
    subst x
    let good := (Finset.univ : Finset (Fin n)).filter fun j => physicalBoundary A (j.val+1) = 0
    have hgood : good.Nonempty := ⟨last, by simp [good, hlast]⟩
    let j := good.min' hgood
    have hj : physicalBoundary A (j.val+1) = 0 := by
      have H : j ∈ good := Finset.min'_mem good hgood
      simpa [good] using H
    have hupper : (0 : Point) < physicalBoundary A j.val := by
      by_cases hj0 : j.val = 0
      · rw [hj0, physicalBoundary_zero]
        exact zero_lt_one
      · let prev : Fin n := ⟨j.val-1, by have := j.isLt; omega⟩
        by_contra! hp
        have hv : prev.val+1 = j.val := by dsimp [prev]; omega
        have hp' : physicalBoundary A (prev.val+1) = 0 := by
          rw [hv]
          exact le_antisymm hp (physicalBoundary A j.val).2.1
        have H : j ≤ prev := Finset.min'_le good _ (by simp [good, hp'])
        change j.val ≤ j.val-1 at H
        omega
    refine ⟨j, (physicalDivision_mem_zero A j).2 ⟨hj, hupper⟩, ?_⟩
    intro i hi
    obtain ⟨hil, hir⟩ := (physicalDivision_mem_zero A i).1 hi
    have hji : j ≤ i := Finset.min'_le good _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil⟩)
    by_contra hne
    have hji' : j.val+1 ≤ i.val := by exact lt_of_le_of_ne hji (Ne.symm hne)
    exact (not_le_of_gt hir) ((ha hji').trans_eq hj)

theorem physicalDivision_piece {n : ℕ} (A : ConnectedGeometry.OrderedPartition n) (j : Fin n) :
    (physicalDivision A).piece (A.order j) = ((physicalDivision A).2 j).2.points := by
  ext x
  simp only [Division.piece, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    change x ∈ (if A.order i = A.order j then ((physicalDivision A).2 i).2.points else ∅) at hi
    split at hi
    · have : i = j := A.order.injective (by assumption)
      exact this ▸ hi
    · exact False.elim hi
  · intro hx
    exact ⟨j, by simpa [physicalDivision] using hx⟩

theorem physicalDivision_connected {n : ℕ} (A : ConnectedGeometry.OrderedPartition n) :
    (physicalDivision A).Connected := by
  intro i
  obtain ⟨j,rfl⟩ := A.order.surjective i
  exact Or.inr ⟨_, physicalDivision_piece A j⟩

theorem physicalDivision_cost {n : ℕ} (hn : 2 ≤ n) (A : ConnectedGeometry.OrderedPartition n)
    (v : Agent n → Valuation)
    (hvirtual : ∀ j : Fin n,
      1/(n : ℝ) ≤ (repeatedValuation (v (A.order j)) (n-1) (by omega)).value
        (A.boundary j.castSucc) (A.boundary j.succ)) :
    ∀ i : Agent n, (v i).toCakeMeasure.measure.real ((physicalDivision A).piece i) ≤ 1/(n : ℝ) := by
  intro i
  obtain ⟨j, rfl⟩ := A.order.surjective i
  let μ := v (A.order j)
  let F := μ.value 0
  let lo := physicalBoundary A (j.val+1)
  let hi := physicalBoundary A j.val
  let t := boundaryCoordinate A
  rw [physicalDivision_piece, Fallback.spanMass_eq_eval, ← Valuation.value_coe_eq_eval]
  change μ.value lo hi ≤ _
  have hbelow : lo ≤ hi := physicalBoundary_antitone A (Nat.le_succ _)
  rcases hbelow.eq_or_lt with he | hlt
  · rw [he, Valuation.value_self]
    positivity
  · have hs : clippedBoundary t j.val < clippedBoundary t (j.val+1) := by
      have hl' : (lo : ℝ) < (hi : ℝ) := hlt
      dsimp [lo,hi,physicalBoundary,t] at hl'
      linarith
    have hzero : t 0 = 0 := by simp [t,boundaryCoordinate,A.first]
    have hMono : MonotoneOn F (Icc 0 1) :=
      fun _ _ _ _ hab => μ.value_mono le_rfl hab
    have hz : F 0 = 0 := μ.value_self 0
    have ho : F 1 = 1 := μ.value_cake
    have H := physical_cost_add_virtual_le_one t hzero j hMono hz ho hs
    have hsum := μ.value_add lo.2.1 hbelow
    change F lo + μ.value lo hi = F hi at hsum
    have hV := hvirtual j
    rw [repeatedValuation_span _ _ _ _ (A.strictMono j.castSucc_lt_succ).le] at hV
    have hr : (0 : ℝ) < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n-1)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hcancel : (1/(n : ℝ))*((n-1 : ℕ) : ℝ) = 1 - 1/(n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      field_simp
    have hvirt := (le_div_iff₀ hr).mp hV
    rw [hcancel] at hvirt
    change F hi - F lo + (repeatedCDF F (t j.succ) - repeatedCDF F (t j.castSucc)) ≤ 1 at H
    change 1 - 1/(n : ℝ) ≤ repeatedCDF F (t j.succ) - repeatedCDF F (t j.castSucc) at hvirt
    linarith

theorem physicalBoundary_from_virtual {n : ℕ} (A : ConnectedGeometry.OrderedPartition n) (j : ℕ)
    (h₀ : (0 : Point) < physicalBoundary A j) (h₁ : physicalBoundary A j < 1) :
    ∃ i : Fin (n+1), physicalBoundary A j = projectPoint (n-1) (A.boundary i) := by
  let t := boundaryCoordinate A
  have hl : clippedBoundary t j < 1 := by
    have hpos : (0 : ℝ) < (physicalBoundary A j : ℝ) := h₀
    change (0 : ℝ) < 1 - clippedBoundary t j at hpos
    linarith
  have hp : 0 < clippedBoundary t j := by
    have hlt : (physicalBoundary A j : ℝ) < 1 := h₁
    change 1 - clippedBoundary t j < 1 at hlt
    linarith
  obtain ⟨i, _, _, he⟩ := clippedBoundary_source t j hp hl
  refine ⟨i, Subtype.ext ?_⟩
  let x : ℝ := physicalBoundary A j
  let a : ℤ := (i.val : ℤ)-1
  have eq : t i = x + a := by
    change t i = (1 - clippedBoundary t j) + ((i.val : ℤ)-1 : ℤ)
    push_cast
    linarith
  have hx : x ∈ Ico 0 1 := ⟨h₀.le,h₁⟩
  have hFrac : fractionalPart x = x := Int.fract_eq_self.mpr hx
  change x = Int.fract (t i)
  rw [eq, Int.fract_add_intCast]
  exact hFrac.symm

private theorem positiveCount_eq {n : ℕ} (hn : 0 < n) (D : Division n) (profile : Profile n)
    (hp : ∀ i, 1/(n : ℝ) ≤ (profile i).measure.real (D.piece i)) :
    ConnectedGeometry.positiveCount D = n := by
  have hall : ∀ i, ConnectedGeometry.hullLeft D i < ConnectedGeometry.hullRight D i := by
    intro i
    by_contra hi
    have hv := hp i
    rw [Measure.real, ConnectedGeometry.null_of_not_positive D (profile i) hi, ENNReal.toReal_zero] at hv
    have hp : 0 < 1/(n : ℝ) := by positivity
    exact hp.not_ge hv
  let e : ConnectedGeometry.PositiveAgent D ≃ Agent n :=
    ⟨Subtype.val, fun i => ⟨i, hall i⟩, fun _ => rfl, fun _ => rfl⟩
  simpa [ConnectedGeometry.positiveCount] using Fintype.card_congr e

def transferDivision {n : ℕ} (D : Division n) : Division n := by
  classical
  exact if h : D.Complete ∧ D.Connected ∧ ConnectedGeometry.positiveCount D = n then
    physicalDivision (ConnectedGeometry.orderedPartition D h.1 h.2.1 h.2.2)
  else ⟨0, Fin.elim0⟩

theorem transferDivision_spec {n : ℕ} (hn : 2 ≤ n) (v : Agent n → Valuation) (D : Division n)
    (hc : D.Complete) (hi : D.Connected)
    (hfair : ∀ i, 1/(n : ℝ) ≤ ((repeatedValuation (v i) (n-1) (by omega)).toCakeMeasure).measure.real
      (D.piece i)) :
    (transferDivision D).Complete ∧ (transferDivision D).Connected ∧
      (∀ i, (v i).toCakeMeasure.measure.real ((transferDivision D).piece i) ≤ 1/(n : ℝ)) ∧
      ∀ j : Fin (transferDivision D).1,
        let left := (transferDivision D).2 j |>.2.1
        let right := (transferDivision D).2 j |>.2.2.1
        (left = 0 ∨ left = 1 ∨ ∃ t ∈ DivisionGeometry.endpoints D, left = projectPoint (n-1) t) ∧
        (right = 0 ∨ right = 1 ∨ ∃ t ∈ DivisionGeometry.endpoints D, right = projectPoint (n-1) t) := by
  classical
  let virtual (i : Agent n) := (repeatedValuation (v i) (n-1) (by omega)).toCakeMeasure
  have hz := positiveCount_eq (by omega : 0 < n) D virtual hfair
  have hD : D.Complete ∧ D.Connected ∧ ConnectedGeometry.positiveCount D = n := ⟨hc,hi,hz⟩
  let A := ConnectedGeometry.orderedPartition D hc hi hz
  have hagree := ConnectedGeometry.orderedPartition_represents D hc hi hz
  unfold transferDivision
  rw [dite_eq_left hD]
  refine ⟨physicalDivision_complete (by omega) A, physicalDivision_connected A,
    physicalDivision_cost hn A v ?_, ?_⟩
  · intro j
    rw [Valuation.value_coe_eq_eval, ← ConnectedGeometry.OrderedPartition.piece_eval A D hagree]
    exact hfair (A.order j)
  · have hEnds (j : ℕ) :
        physicalBoundary A j = 0 ∨ physicalBoundary A j = 1 ∨
          ∃ t ∈ DivisionGeometry.endpoints D, physicalBoundary A j = projectPoint (n-1) t := by
      by_cases h0 : physicalBoundary A j = 0
      · exact Or.inl h0
      by_cases h1 : physicalBoundary A j = 1
      · exact Or.inr (Or.inl h1)
      have hp : (0 : Point) < physicalBoundary A j :=
        lt_of_le_of_ne (physicalBoundary A j).2.1 (Ne.symm h0)
      have ht : physicalBoundary A j < 1 := lt_of_le_of_ne (physicalBoundary A j).2.2 h1
      obtain ⟨k, hk⟩ := physicalBoundary_from_virtual A j hp ht
      have hz : A.boundary k ≠ 0 := by
        intro he
        rw [he] at hk
        exact h0 (hk.trans (Subtype.ext (by simp [projectPoint])))
      have ho : A.boundary k ≠ 1 := by
        intro he
        rw [he] at hk
        exact h0 (hk.trans (Subtype.ext (by simp [projectPoint])))
      have hkv : k.val < n := by
        by_contra! H
        have he : k = Fin.last n := Fin.ext (by have := k.isLt; simp; omega)
        exact ho (he.symm ▸ A.last)
      let l : Fin n := ⟨k.val, hkv⟩
      have hkl : l.castSucc = k := Fin.ext rfl
      let p := A.order l
      have he : A.boundary k ∈ frontier (D.piece p) := by
        have hb : A.boundary l.castSucc < A.boundary l.succ := A.strictMono l.castSucc_lt_succ
        have hclosure := closure_mono (hagree l).1
        rw [closure_Ioo hb.ne] at hclosure
        have hkC : A.boundary k ∈ closure (D.piece p) := by
          rw [← hkl]
          exact hclosure ⟨le_rfl, hb.le⟩
        have hmono : D.piece p ⊆ Ici (A.boundary k) := by
          rw [← hkl]
          exact (hagree l).2.trans Icc_subset_Ici_self
        have hkPos : (0 : Point) < A.boundary k := lt_of_le_of_ne (A.boundary k).2.1 hz.symm
        have hIC := interior_mono hmono
        rw [interior_Ici' (show (Iio (A.boundary k)).Nonempty from ⟨(0 : Point),hkPos⟩)] at hIC
        exact ⟨hkC, fun hn => (lt_irrefl _ : ¬A.boundary k < A.boundary k) (hIC hn)⟩
      exact Or.inr (Or.inr ⟨A.boundary k, Combine.frontier_piece_mem_endpoints D p he, hk⟩)
    intro j
    exact ⟨hEnds (j.val+1), hEnds j.val⟩

/-- A virtual prefix request always has a same-kind physical translation.
At integer cut targets the physical zero-cut reply can be discarded. -/
def translateQuery {n : ℕ} (r : ℕ) : RobertsonWebb.Query (Agent n) → RobertsonWebb.Query (Agent n)
  | .eval i _ x _ => .eval i 0 (projectPoint r x) (projectPoint r x).2.1
  | .cut i _ a => .cut i 0 (fractionalPart ((r : ℝ)*a))

private def cutReplyPoint (r : ℕ) (a : ℝ) (y : Point) : Point :=
  let t := (r : ℝ)*a
  if fractionalPart t = 0 then clampPoint a
  else clampPoint (((⌊t⌋ : ℤ)+(y : ℝ))/r)

def translateReply {n : ℕ} (r : ℕ) :
    (q : RobertsonWebb.Query (Agent n)) → (translateQuery r q).Reply → q.Reply
  | .eval _ _ x _, v => (((⌊(r : ℝ)*(x : ℝ)⌋ : ℤ) : ℝ)+(show ℝ from v))/(r : ℝ)
  | .cut _ _ a, reply => reply.map (cutReplyPoint r a)

theorem translateEval_spec (v : Valuation) {r : ℕ} (hr : 0 < r) (x : Point) :
    ((⌊(r : ℝ)*(x : ℝ)⌋ : ℤ) + v.value 0 (projectPoint r x)) / r =
      (repeatedValuation v r hr).value 0 x := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hx : (r : ℝ)*(x : ℝ) ∈ Icc 0 (r : ℝ) :=
    ⟨mul_nonneg hrR.le x.2.1, (mul_le_of_le_one_right hrR.le x.2.2)⟩
  have H := repeatedValuation_prefix v hr hx
  rw [show (r : ℝ)*(x : ℝ)/r = x by field_simp] at H
  exact H.symm

theorem translateCut_feasible (v : Valuation) (r : ℕ) (a : ℝ) :
    0 ≤ fractionalPart ((r : ℝ)*a) ∧ fractionalPart ((r : ℝ)*a) ≤ v.value 0 1 := by
  rw [Valuation.value_cake]
  exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem translateCut_spec (v : Valuation) {r : ℕ} (hr : 0 < r)
    {a : ℝ} (ha : a ∈ Icc 0 1) (y : Point) (hy : v.value 0 y = fractionalPart ((r : ℝ)*a)) :
    let x := cutReplyPoint r a y
    (repeatedValuation v r hr).value 0 x = a ∧
      (projectPoint r x = 0 ∨ projectPoint r x = y) := by
  let t := (r : ℝ)*a
  let F := v.value 0
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have ht : t ∈ Icc 0 (r : ℝ) :=
    ⟨mul_nonneg hrR.le ha.1, mul_le_of_le_one_right hrR.le ha.2⟩
  have hF0 : F 0 = 0 := v.value_self 0
  have hF1 : F 1 = 1 := v.value_cake
  have heval (x : Point) : (repeatedValuation v r hr).value 0 x =
      repeatedCDF F ((r : ℝ)*(x : ℝ))/r := (translateEval_spec v hr x).symm
  dsimp only
  by_cases hzero : fractionalPart t = 0
  · rw [cutReplyPoint, ite_eq_left hzero]
    have hx : (clampPoint a : ℝ) = a := by simpa using congrArg Subtype.val (projIcc_of_mem zero_le_one ha)
    have hf : (⌊t⌋ : ℝ) = t := by
      unfold fractionalPart Int.fract at hzero
      linarith
    refine ⟨?_, Or.inl (Subtype.ext ?_)⟩
    · rw [heval, hx, repeatedCDF, hzero, hF0, hf]
      change (t+0)/(r : ℝ) = a
      simp [t, mul_comm, hrR.ne']
    · change fractionalPart ((r : ℝ)*(clampPoint a : ℝ)) = 0
      rwa [hx]
  · rw [cutReplyPoint, ite_eq_right hzero]
    let j : ℤ := ⌊t⌋
    have hj : (0 : ℝ) ≤ j := by exact_mod_cast (Int.floor_nonneg.mpr ht.1)
    have hfract : 0 < fractionalPart t :=
      lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hzero)
    have hjlt : (j : ℝ) < r := by
      unfold fractionalPart Int.fract at hfract
      exact (show (j : ℝ) < t by linarith).trans_le ht.2
    have hjle : (j : ℝ)+1 ≤ r := by
      have hjlt' : j < (r : ℤ) := by exact_mod_cast hjlt
      exact_mod_cast (Int.add_one_le_iff.mpr hjlt')
    let z : ℝ := ((j : ℝ)+y)/r
    have hz : z ∈ Icc 0 1 := ⟨div_nonneg (add_nonneg hj y.2.1) hrR.le, (div_le_one hrR).2 (by linarith [y.2.2])⟩
    have hclamp : (clampPoint z : ℝ) = z :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    have hz' : (r : ℝ)*(clampPoint z : ℝ) = (y : ℝ)+j := by
      rw [hclamp]
      dsimp [z]
      field_simp
      ring
    have hy1 : (y : ℝ) < 1 := by
      by_contra! hn
      have hy' : (y : ℝ) = 1 := le_antisymm y.2.2 hn
      rw [hy', Valuation.value_cake] at hy
      exact (Int.fract_lt_one t).ne hy.symm
    have hF : fractionalPart (y : ℝ) = (y : ℝ) := Int.fract_eq_self.mpr ⟨y.2.1, hy1⟩
    change (repeatedValuation v r hr).value 0 (clampPoint z) = a ∧
      (projectPoint r (clampPoint z) = 0 ∨ projectPoint r (clampPoint z) = y)
    refine ⟨?_, Or.inr (Subtype.ext ?_)⟩
    · rw [heval, hz', repeatedCDF_add_int, repeatedCDF_on_unit hF0 hF1 y.2]
      change (v.value 0 y + (j : ℝ))/r = a
      rw [hy]
      change (Int.fract t + (⌊t⌋ : ℝ))/r = a
      rw [Int.fract, sub_add_cancel]
      simp [t, mul_comm, hrR.ne']
    · change Int.fract ((r : ℝ)*(clampPoint z : ℝ)) = (y : ℝ)
      rw [hz', Int.fract_add_intCast]
      exact hF

end FairDivision.Cake.Copies
