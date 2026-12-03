import CutEvalTradeoff.Statements
import RandomizedProportionalCake.Lower.ValueTreeReplay
import Mathlib.MeasureTheory.Measure.Sub

/-! Affine changes of the published ternary value trees and deterministic replay. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Lower

open FairDivision.Cake MeasureTheory Set
open RandomizedProportionalCake.ValueTree
open scoped ENNReal

open RandomizedProportionalCake.ValueTreeReplay (Ledger Completion)

variable {n : ℕ} {P : Parameters}

/-- A signed affine change around uniform density. -/
def tilt (s a : ℝ) : ℝ := 1 + s * (a - 1)

structure ScaleAdmissible (P : Parameters) (s : ℝ) : Prop where
  abs_lt_one : |s| < 1
  bias_small : 8 * (P.C / (P.depth : ℝ)) ≤ 1 - |s|

/-- The bounds on all measurable sets also make the compiled profiles comparable. -/
def DensityBand (a b : ℝ) (profile : NormalizedProfile n) : Prop :=
  ∀ i (S : Set Point), MeasurableSet S →
    a * (volume : Measure Point).real S ≤ (cakeProfile profile i).measure.real S ∧
    (cakeProfile profile i).measure.real S ≤ b * (volume : Measure Point).real S

/-- A completion fixes the choices and brings the resulting bounded, positive
piecewise affine cumulative function into the common normalized profile model. -/
structure ShiftedCompletion (L : Ledger P n) (s : ℝ) where
  selectors : Fin n → Selector
  agrees : ∀ i, (L.trees i).Agrees (selectors i)
  baseRank : Fin n → Point ≃o Point
  fits : ∀ i, FitsCDF P (selectors i) (baseRank i)
  profile : NormalizedProfile n
  rank : Fin n → Point ≃o Point
  rank_eq : ∀ i (x : Point), (rank i x).val = (1 - s) * x.val + s * (baseRank i x).val
  eval_eq : ∀ i (x y : Point), x ≤ y →
    (cakeProfile profile i).eval x y = (rank i y).val - (rank i x).val
  local_density : ∀ i p, p.length = P.depth → ∀ S : Set Point,
    MeasurableSet S → S ⊆ physicalCell p →
    (cakeProfile profile i).measure.real S =
      tilt s (density P (selectors i) p) * (volume : Measure Point).real S
  density_band : DensityBand (1 - |s|) (1 + |s|) profile

private def tiltedMeasure (m : CakeMeasure) (s : ℝ) : Measure Point :=
  if 0 ≤ s then
    ENNReal.ofReal (1 - s) • (volume : Measure Point) + ENNReal.ofReal s • m.measure
  else
    ENNReal.ofReal (1 - s) • (volume : Measure Point) - ENNReal.ofReal (-s) • m.measure

private def tiltedCakeMeasure (m : CakeMeasure) (s : ℝ) : CakeMeasure where
  measure := tiltedMeasure m s
  finite := by
    letI := (volume : Measure Point).smul_finite (c := ENNReal.ofReal (1 - s)) ENNReal.ofReal_ne_top
    letI := m.measure.smul_finite (c := ENNReal.ofReal s) ENNReal.ofReal_ne_top
    unfold tiltedMeasure
    split <;> infer_instance
  atomless := by
    constructor
    intro x
    unfold tiltedMeasure
    split
    · simp
    · apply le_antisymm _ bot_le
      exact ((Measure.sub_le : _ - _ ≤ _ ) {x}).trans_eq (by simp)

private theorem tiltedMeasure_real (m : CakeMeasure) (s : ℝ) (hs : |s| < 1)
    (hm : ∀ S : Set Point, MeasurableSet S →
      m.measure.real S ≤ 2 * (volume : Measure Point).real S)
    (S : Set Point) (hS : MeasurableSet S) :
    (tiltedMeasure m s).real S = (1 - s) * (volume : Measure Point).real S + s * m.measure.real S := by
  have hs' := abs_lt.mp hs
  have hcoef : 0 ≤ 1 - s := by linarith only [hs'.2]
  letI := (volume : Measure Point).smul_finite (c := ENNReal.ofReal (1 - s)) ENNReal.ofReal_ne_top
  by_cases hsgn : 0 ≤ s
  · letI := m.measure.smul_finite (c := ENNReal.ofReal s) ENNReal.ofReal_ne_top
    rw [tiltedMeasure, ite_eq_left hsgn, measureReal_add_apply]
    simp only [Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hcoef, ENNReal.toReal_ofReal hsgn]
  · have hsneg : 0 ≤ -s := by linarith only [le_of_not_ge hsgn]
    rw [tiltedMeasure, ite_eq_right hsgn]
    let a : Measure Point := ENNReal.ofReal (1 - s) • (volume : Measure Point)
    let b : Measure Point := ENNReal.ofReal (-s) • m.measure
    haveI : IsFiniteMeasure a := (volume : Measure Point).smul_finite ENNReal.ofReal_ne_top
    haveI : IsFiniteMeasure b := m.measure.smul_finite ENNReal.ofReal_ne_top
    have ha (A : Set Point) : a.real A = (1 - s) * (volume : Measure Point).real A := by
      simp [a, Measure.real, Measure.smul_apply, ENNReal.toReal_ofReal hcoef]
    have hb (A : Set Point) : b.real A = (-s) * m.measure.real A := by
      simp [b, Measure.real, Measure.smul_apply, ENNReal.toReal_ofReal hsneg]
    have hba : b ≤ a := by
      rw [Measure.le_iff]
      intro A hA
      apply (ENNReal.toReal_le_toReal (measure_ne_top b _) (measure_ne_top a _)).mp
      change b.real A ≤ a.real A
      rw [ha, hb]
      exact (mul_le_mul_of_nonneg_left (hm A hA) hsneg).trans
        (by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
          linarith only [hs'.1])
    change (a - b).real S = _
    rw [Measure.real, Measure.sub_apply hS hba,
      ENNReal.toReal_sub_of_le (hba S) (measure_ne_top a S)]
    change a.real S - b.real S = _
    rw [ha, hb]
    ring

private theorem affine_band {s a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ 2 * b) :
    (1 - |s|) * b ≤ (1 - s) * b + s * a ∧
      (1 - s) * b + s * a ≤ (1 + |s|) * b := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    constructor
    · linarith only [mul_nonneg hs ha]
    · linarith only [mul_le_mul_of_nonneg_left hab hs]
  · rw [abs_of_neg hs]
    constructor
    · linarith only [mul_le_mul_of_nonpos_left hab hs.le]
    · linarith only [mul_nonpos_of_nonpos_of_nonneg hs.le ha]

private theorem tiltedRank (v : Valuation) {a : ℝ} (ha : 0 < a)
    (hband : ∀ S : Set Point, MeasurableSet S →
      a * (volume : Measure Point).real S ≤ v.toCakeMeasure.measure.real S) :
    ∃ rank : Point ≃o Point, ∀ x : Point, (rank x).val = v.toCakeMeasure.eval 0 x := by
  let m := v.toCakeMeasure
  let f : Point → ℝ := m.eval 0
  have hf0 : f 0 = 0 := m.eval_self 0
  have hf1 : f 1 = 1 := by
    change m.eval 0 1 = 1
    change (m.measure (Icc (0 : Point) 1)).toReal = 1
    rw [show Icc (0 : Point) 1 = univ by exact Icc_bot_top, v.normalized, ENNReal.toReal_one]
  have hStrict : StrictMono f := by
    intro x y hxy
    have hlength : 0 < (volume : Measure Point).real (Icc x y) := by
      rw [Measure.real, unitInterval.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy.le)]
      exact sub_pos.mpr hxy
    have hpos : 0 < m.eval x y :=
      (mul_pos ha hlength).trans_le (hband _ measurableSet_Icc)
    have hsum := m.eval_add (show (0 : Point) ≤ x from bot_le) hxy.le
    change f x + m.eval x y = f y at hsum
    linarith only [hpos, hsum]
  let F : Point → Point := fun x => ⟨f x, by
    have h0 := hStrict.monotone (show (0 : Point) ≤ x from bot_le)
    have h1 := hStrict.monotone (show x ≤ (1 : Point) from le_top)
    rw [hf0] at h0
    rw [hf1] at h1
    exact ⟨h0, h1⟩⟩
  have hF : StrictMono F := fun _ _ hxy => hStrict hxy
  have hs : Function.Surjective F := by
    intro y
    have hy : y.val ∈ Icc (f 0) (f 1) := by rw [hf0, hf1]; exact y.property
    obtain ⟨x, hx⟩ := intermediate_value_univ (0 : Point) 1 (m.continuous_cumulative 0) hy
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono F hF) hs, fun _ => rfl⟩

private theorem normalized_tilt (m : CakeMeasure) (hOne : m.total = 1) (s : ℝ)
    (hs : |s| < 1) (hupper : ∀ S : Set Point, MeasurableSet S →
      m.measure.real S ≤ 2 * (volume : Measure Point).real S) :
    ∃ v : Valuation, ∀ S : Set Point, MeasurableSet S →
      v.toCakeMeasure.measure.real S =
        (1 - s) * (volume : Measure Point).real S + s * m.measure.real S := by
  let m' := tiltedCakeMeasure m s
  have hTU : (m'.measure univ).toReal = 1 := by
    change (tiltedMeasure m s).real univ = 1
    rw [tiltedMeasure_real m s hs hupper univ MeasurableSet.univ]
    change (1 - s) * ((volume : Measure Point) univ).toReal + s * m.total = 1
    simp [hOne]
  have hμ : m'.measure univ = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top m'.measure univ), hTU, ENNReal.ofReal_one]
  exact ⟨⟨m', hμ⟩, fun S hS => tiltedMeasure_real m s hs hupper S hS⟩

theorem shiftedCompletion_exists (L : Ledger P n) (s : ℝ)
    (hs : ScaleAdmissible P s) : Nonempty (ShiftedCompletion L s) := by
  obtain ⟨base⟩ := Completion.exists .cake L
  have exists_tilt (i : Fin n) :
      ∃ v : Valuation, ∀ S : Set Point, MeasurableSet S →
        v.toCakeMeasure.measure.real S =
          (1 - s) * (volume : Measure Point).real S + s * (base i).goods.measure.real S :=
    normalized_tilt (base i).goods (base i).goodsTotal s hs.abs_lt_one
      (fun S hS => ((measureDensity (base i).fits (base i).uses).1 S hS).1)
  choose v hv using exists_tilt
  have hBand : DensityBand (1 - |s|) (1 + |s|) v := by
    intro i S hS
    change (1 - |s|) * (volume : Measure Point).real S ≤ (v i).toCakeMeasure.measure.real S ∧
      (v i).toCakeMeasure.measure.real S ≤ (1 + |s|) * (volume : Measure Point).real S
    rw [hv i S hS]
    exact affine_band (s := s) measureReal_nonneg
      (((measureDensity (base i).fits (base i).uses).1 S hS).1)
  have hExistsRank (i : Fin n) := tiltedRank (v i) (sub_pos.mpr hs.abs_lt_one)
    (fun S hS => (hBand i S hS).1)
  choose rank hrank using hExistsRank
  refine ⟨⟨fun i => (base i).selector, fun i => (base i).agrees,
    fun i => (base i).cdf, fun i => (base i).fits, v, rank, ?_, ?_, ?_, hBand⟩⟩
  · intro i x
    rw [hrank]
    change (v i).toCakeMeasure.measure.real (Icc (0 : Point) x) = _
    rw [hv i _ measurableSet_Icc]
    rw [show (base i).goods.measure.real (Icc 0 x) = (base i).goods.eval 0 x from rfl,
      ((base i).evals 0 x bot_le).1]
    have hzero : (base i).cdf 0 = 0 := (base i).cdf.map_bot
    rw [hzero]
    simp only [Measure.real, unitInterval.volume_Icc, show ((0 : Point) : ℝ) = 0 by rfl, sub_zero]
    rw [ENNReal.toReal_ofReal x.property.1]
  · intro i x y hxy
    change (v i).toCakeMeasure.eval x y = _
    rw [hrank, hrank]
    linarith only [(v i).toCakeMeasure.eval_add (show (0 : Point) ≤ x from bot_le) hxy]
  · intro i p hp S hS hsub
    change (v i).toCakeMeasure.measure.real S = _
    rw [hv i S hS, (measureDensity (base i).fits (base i).uses).2 p hp S hS hsub]
    unfold tilt
    ring

private def tiltedLeft (s : ℝ) (P : Parameters) (T : Selector) (p : Path) : ℝ :=
  (1 - s) * left p + s * massLeft P T p

private def tiltedRight (s : ℝ) (P : Parameters) (T : Selector) (p : Path) : ℝ :=
  (1 - s) * right p + s * massRight P T p

private def tiltedCell (s : ℝ) (P : Parameters) (T : Selector) (p : Path) (y : Point) : Prop :=
  tiltedLeft s P T p ≤ y.val ∧ y.val ≤ tiltedRight s P T p

private theorem tiltedRight_eq (s : ℝ) (P : Parameters) (T : Selector) (p : Path) :
    tiltedRight s P T p = tiltedLeft s P T p + tilt s (density P T p) * width p := by
  unfold tiltedRight tiltedLeft tilt massRight right
  ring

private theorem tilted_child_junctions (s : ℝ) (P : Parameters) (T : Selector) (p : Path) :
    tiltedLeft s P T (p ++ [0]) = tiltedLeft s P T p ∧
    tiltedLeft s P T (p ++ [1]) = tiltedRight s P T (p ++ [0]) ∧
    tiltedLeft s P T (p ++ [2]) = tiltedRight s P T (p ++ [1]) ∧
    tiltedRight s P T (p ++ [2]) = tiltedRight s P T p := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := massChildJunctions P T p
  constructor
  · rw [tiltedLeft, tiltedLeft, h₀, (physical_child p 0).1]
    norm_num
  constructor
  · rw [tiltedLeft, tiltedRight, h₁, (physical_child p 1).1, (physical_child p 0).2]
    norm_num
  constructor
  · rw [tiltedLeft, tiltedRight, h₂, (physical_child p 2).1, (physical_child p 1).2]
    norm_num
  · rw [tiltedRight, tiltedRight, h₃, (physical_child p 2).2, right]
    norm_num
    left
    ring

private theorem tilted_child (s : ℝ) (P : Parameters) (T : Selector)
    (p : Path) (y : Point) (hAt : tiltedCell s P T p y) :
    ∃ c : Child, tiltedCell s P T (p ++ [c]) y ∧
      (y.val ≤ tiltedRight s P T (p ++ [1]) → c ≠ 2) ∧
      (tiltedRight s P T (p ++ [0]) < y.val → c ≠ 0) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := tilted_child_junctions s P T p
  by_cases hLeft : y.val ≤ tiltedRight s P T (p ++ [0])
  · exact ⟨0, ⟨h₀ ▸ hAt.1, hLeft⟩, fun _ => by decide, fun h => (h.not_ge hLeft).elim⟩
  by_cases hMiddle : y.val ≤ tiltedRight s P T (p ++ [1])
  · exact ⟨1, ⟨h₁ ▸ (not_le.mp hLeft).le, hMiddle⟩, fun _ => by decide, fun _ => by decide⟩
  exact ⟨2, ⟨h₂ ▸ (not_le.mp hMiddle).le, h₃ ▸ hAt.2⟩,
    fun h => (hMiddle h).elim, fun _ => by decide⟩

private theorem tilt_density_pos (P : Parameters) (s : ℝ) (hs : ScaleAdmissible P s)
    (T : Selector) (p : Path) : 0 < tilt s (density P T p) := by
  have hb := affine_band (s := s) (b := 1) (treeBounds P T p).1.le
    (by simpa using (treeBounds P T p).2.1)
  apply (sub_pos.mpr hs.abs_lt_one).trans_le
  unfold tilt
  linarith only [hb.1]

private theorem special_tilt_le (P : Parameters) (s : ℝ) (hs : ScaleAdmissible P s)
    (T : Selector) (p : Path) (h : Child) (hChoice : T p = h) :
    2 * tilt s (density P T (p ++ [h])) ≤ 3 * tilt s (density P T p) := by
  let d := density P T p
  let d' := density P T (p ++ [h])
  let δ := P.C / (P.depth : ℝ)
  have hC : 0 ≤ P.C := by linarith only [P.one_le_C]
  have hδ : 0 ≤ δ := div_nonneg hC (Nat.cast_nonneg _)
  have hd : 0 < d := (treeBounds P T p).1
  have hd₂ : d ≤ 2 := (treeBounds P T p).2.1
  have hΔ : 0 ≤ d' - d ∧ d' - d ≤ 2 * δ := by
    have hChild := (childCharts P T p h).1
    change d' = d * P.multiplier d (T p) h at hChild
    rw [hChild, hChoice, Parameters.multiplier]
    split
    · simp [hδ]
    · rw [ite_eq_left rfl, Parameters.beta]
      change 0 ≤ d * (1 + δ) - d ∧ d * (1 + δ) - d ≤ 2 * δ
      constructor
      · linarith only [mul_nonneg hd.le hδ]
      · linarith only [mul_le_mul_of_nonneg_right hd₂ hδ]
  have hScaled : s * (d' - d) ≤ 2 * δ :=
    (mul_le_mul_of_nonneg_right ((le_abs_self s).trans hs.abs_lt_one.le) hΔ.1).trans
      (by simpa using hΔ.2)
  have hBase : 1 - |s| ≤ tilt s d := by
    have hb := affine_band (s := s) (b := 1) hd.le (by simpa using hd₂)
    unfold tilt
    linarith only [hb.1]
  change 2 * tilt s d' ≤ 3 * tilt s d
  have hb := hs.bias_small
  change 8 * δ ≤ 1 - |s| at hb
  unfold tilt at *
  linarith only [hBase, hScaled, hδ, hb]

private theorem tilted_fresh_child (s : ℝ) (P : Parameters) (hs : ScaleAdmissible P s)
    (T : Selector) (p : Path) (y : Point) (hAt : tiltedCell s P T p y) :
    ∃ h c : Child, h ≠ c ∧ tiltedCell s P (Function.update T p h) (p ++ [c]) y := by
  let midpoint := (tiltedLeft s P T p + tiltedRight s P T p) / 2
  let h : Child := if y.val ≤ midpoint then 2 else 0
  let T' := Function.update T p h
  have hTp : T' p = h := Function.update_self p h T
  obtain ⟨hd, hm⟩ := chart_update_self P T p h
  have hml : tiltedLeft s P T' p = tiltedLeft s P T p := by
    dsimp [tiltedLeft, T']
    rw [hm]
  have hmr : tiltedRight s P T' p = tiltedRight s P T p := by
    rw [tiltedRight_eq, tiltedRight_eq, hml]
    have he : density P T' p = density P T p := hd
    rw [he]
  have hAt' : tiltedCell s P T' p y := by simpa [tiltedCell, hml, hmr] using hAt
  have hhalf :
      2 * (tiltedRight s P T' (p ++ [h]) - tiltedLeft s P T' (p ++ [h])) ≤
        tiltedRight s P T' p - tiltedLeft s P T' p := by
    rw [tiltedRight_eq s P T' (p ++ [h]), tiltedRight_eq s P T' p, add_sub_cancel_left,
      add_sub_cancel_left, width_child]
    have h := mul_le_mul_of_nonneg_right (special_tilt_le P s hs T' p h hTp)
      (div_nonneg (width_pos p).le (show (0 : ℝ) ≤ 3 by norm_num))
    linarith only [h]
  obtain ⟨c, hc, havoid₂, havoid₀⟩ := tilted_child s P T' p y hAt'
  refine ⟨h, c, ?_, hc⟩
  obtain ⟨hJ₀, hJ₁, hJ₂, hJ₃⟩ := tilted_child_junctions s P T' p
  by_cases hMid : y.val ≤ midpoint
  · have he : h = 2 := ite_eq_left hMid
    rw [he, hJ₃, hJ₂, hmr, hml] at hhalf
    rw [he]
    apply Ne.symm (havoid₂ ?_)
    unfold midpoint at hMid
    linarith only [hhalf, hMid]
  · have he : h = 0 := ite_eq_right hMid
    rw [he, hJ₀, hmr, hml] at hhalf
    rw [he]
    apply Ne.symm (havoid₀ ?_)
    have hY := not_le.mp hMid
    unfold midpoint at hY
    linarith only [hhalf, hY]

private theorem expose_tilted_inverse (A : Partial P) (s : ℝ) (hs : ScaleAdmissible P s)
    (y : Point) :
    ∃ B p, OnePathExtension A B p ∧ ∀ T : Selector, B.Agrees T → tiltedCell s P T p y := by
  apply exposeRootToLeaf A (fun T p => tiltedCell s P T p y)
  · intro T T' p hd hm
    unfold tiltedCell tiltedLeft tiltedRight massRight
    rw [hd, hm]
  · intro T p hAt
    obtain ⟨c, hc, _, _⟩ := tilted_child s P T p y hAt
    exact ⟨c, hc⟩
  · exact fun T p => tilted_fresh_child s P hs T p y
  · intro T hT
    unfold tiltedCell
    have hL : tiltedLeft s P T [] = 0 := by simp [tiltedLeft, massLeft, nodeData]
    have hR : tiltedRight s P T [] = 1 := by
      simp [tiltedRight, massRight, massLeft, density, nodeData]
    rw [hL, hR]
    exact y.property

private theorem ShiftedCompletion.rank_on_leaf {L : Ledger P n} {s : ℝ} (C : ShiftedCompletion L s)
    (i : Fin n) (p : Path) (hp : p.length = P.depth) (x : Point) (hx : x ∈ physicalCell p) :
    (C.rank i x).val = tiltedLeft s P (C.selectors i) p +
      tilt s (density P (C.selectors i) p) * (x.val - left p) := by
  rw [C.rank_eq, (C.fits i).2.2.2 p hp x hx]
  unfold tiltedLeft tilt
  ring

private theorem shifted_ledger_extension (L : Ledger P n) (i : Fin n)
    {B : Partial P} {p : Path} (hPath : OnePathExtension (L.trees i) B p) :
    ∃ L' : Ledger P n, L.Refines L' ∧ L'.trees i = B ∧
      (∀ j, L'.counts j = L.counts j + if j = i then 1 else 0) := by
  let L' : Ledger P n := {
    trees := Function.update L.trees i B
    counts := fun j => L.counts j + if j = i then 1 else 0
    heavyBound := by
      intro j q hq
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self, eq_self, ite_true] using
          (newHeavyBound hPath q hq).trans (Nat.add_le_add_right (L.heavyBound i q hq) 1)
      · simpa only [Function.update_of_ne hj, ite_eq_right hj, add_zero] using L.heavyBound j q hq }
  have href : L.Refines L' := by
    intro j
    by_cases hj : j = i
    · subst j
      change (L.trees i).Refines (Function.update L.trees i B i)
      rw [Function.update_self]
      exact hPath.1
    · change (L.trees j).Refines (Function.update L.trees i B j)
      rw [Function.update_of_ne hj]
      exact Partial.Refines.refl _
  exact ⟨L', href, Function.update_self i B L.trees, fun _ => rfl⟩

theorem shiftedProbe (L : Ledger P n) (s : ℝ) (hs : ScaleAdmissible P s)
    (i : Fin n) (ask : Probe) :
    ∃ (L' : Ledger P n) (p : Path) (answer : Point),
      L.Refines L' ∧
      (∀ j, L'.counts j = L.counts j + if j = i then 1 else 0) ∧
      (L'.trees i).Exposed p ∧ ask.physicalEnd answer ∈ physicalCell p ∧
      ∀ C : ShiftedCompletion L' s, ask.Answered (C.rank i) answer := by
  cases ask with
  | «prefix» x =>
    obtain ⟨B, p, a, hPath, hx, hanswer⟩ := answerProbe (L.trees i) (.prefix x)
    obtain ⟨L', href, heq, hcount⟩ := shifted_ledger_extension L i hPath
    obtain ⟨C₀⟩ := shiftedCompletion_exists L' s hs
    refine ⟨L', p, C₀.rank i x, href, hcount, heq.symm ▸ hPath.2.1, hx, ?_⟩
    intro C
    change C.rank i x = C₀.rank i x
    have h₀ : C₀.baseRank i x = a := hanswer _ _ (heq ▸ C₀.agrees i) (C₀.fits i)
    have h₁ : C.baseRank i x = a := hanswer _ _ (heq ▸ C.agrees i) (C.fits i)
    apply Subtype.ext
    rw [C.rank_eq, C₀.rank_eq, h₀, h₁]
  | inverse y =>
    obtain ⟨B, p, hPath, hAt⟩ := expose_tilted_inverse (L.trees i) s hs y
    obtain ⟨L', href, heq, hcount⟩ := shifted_ledger_extension L i hPath
    obtain ⟨C₀⟩ := shiftedCompletion_exists L' s hs
    let T := C₀.selectors i
    let a := tiltedLeft s P T p
    let d := tilt s (density P T p)
    have hd : 0 < d := tilt_density_pos P s hs T p
    have htarget := hAt T (heq ▸ C₀.agrees i)
    have hyl : a ≤ y.val := htarget.1
    have hyr : y.val ≤ a + d * width p := by
      have h := htarget.2
      rwa [tiltedRight_eq] at h
    let z := (y.val - a) / d
    have hz₀ : 0 ≤ z := div_nonneg (sub_nonneg.mpr hyl) hd.le
    have hz₁ : z ≤ width p := (div_le_iff₀ hd).mpr (by linarith only [hyr])
    let x : Point := ⟨left p + z, (gridGeometry.1 p).1.trans (by linarith only [hz₀]),
      (add_le_add_right hz₁ (left p)).trans (gridGeometry.1 p).2.2⟩
    have hx : x ∈ physicalCell p := ⟨by dsimp [x]; linarith only [hz₀],
      add_le_add_right hz₁ (left p)⟩
    refine ⟨L', p, x, href, hcount, heq.symm ▸ hPath.2.1, hx, ?_⟩
    intro C
    change (C.rank i).symm y = x
    apply (C.rank i).injective
    rw [OrderIso.apply_symm_apply]
    apply Subtype.ext
    rw [C.rank_on_leaf i p hPath.2.1.1 x hx]
    obtain ⟨hdEq, hmEq⟩ := exposedChart B hPath.2.1 (C.selectors i) T
      (heq ▸ C.agrees i) (heq ▸ C₀.agrees i)
    rw [hdEq]
    unfold tiltedLeft
    rw [hmEq]
    change y.val = a + d * ((left p + (y.val - a) / d) - left p)
    field_simp [hd.ne'] <;> ring

end CutEvalTradeoff.Lower
