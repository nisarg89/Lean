import BalancedFairDivision.Addendum.CakeAdversaryAssembly
import BalancedFairDivision.Addendum.CakePerturbation
import BalancedFairDivision.Addendum.CakeTranscriptLimits
import Mathlib.MeasureTheory.Measure.Stieltjes

/-! Cumulative realizations and transcript tracking for the rigid cake adversary. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeRigidMeasureLedger

open CakeQueryModel CakeTranscriptLimits MeasureTheory Set Filter
open scoped Topology

private noncomputable def clamp (point : ℝ) : CakeQueryModel.Point :=
  ⟨max 0 (min 1 point), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clamp_coe (point : CakeQueryModel.Point) : clamp point = point := by
  apply Subtype.ext
  exact (congrArg (max 0) (min_eq_right point.property.2)).trans (max_eq_right point.property.1)

private noncomputable def stieltjes {cumulative : CakeQueryModel.Point → ℝ}
    (hcont : Continuous cumulative) (hmono : Monotone cumulative) : StieltjesFunction ℝ where
  toFun := cumulative ∘ clamp
  mono' := hmono.comp (fun _ _ hle => max_le_max_left _ (min_le_min_left _ hle))
  right_continuous' _ := (hcont.comp (by
    apply Continuous.subtype_mk
    exact continuous_const.max (continuous_const.min continuous_id))).continuousAt.continuousWithinAt

private theorem stieltjes_interval {cumulative : CakeQueryModel.Point → ℝ}
    (hcont : Continuous cumulative) (hmono : Monotone cumulative) (left right : ℝ) :
    (stieltjes hcont hmono).measure (Icc left right) =
      ENNReal.ofReal (cumulative (clamp right) - cumulative (clamp left)) := by
  have hcontinuous : Continuous (stieltjes hcont hmono : ℝ → ℝ) :=
    hcont.comp (by
      apply Continuous.subtype_mk
      exact continuous_const.max (continuous_const.min continuous_id))
  rw [StieltjesFunction.measure_Icc, hcontinuous.continuousAt.continuousWithinAt.leftLim_eq]
  rfl

/-- The atomless probability measure realizing a normalized continuous cumulative. -/
noncomputable def valuation {cumulative : CakeQueryModel.Point → ℝ}
    (hcont : Continuous cumulative) (hmono : Monotone cumulative)
    (hnorm : Normalized cumulative) : Valuation := by
  let measure := (stieltjes hcont hmono).measure
  have hfull : measure (Icc (0 : ℝ) 1) = 1 := by
    change (stieltjes hcont hmono).measure (Icc (0 : ℝ) 1) = 1
    rw [stieltjes_interval, show clamp 0 = leftEndpoint from clamp_coe leftEndpoint,
      show clamp 1 = rightEndpoint from clamp_coe rightEndpoint, hnorm.1, hnorm.2,
      sub_zero, ENNReal.ofReal_one]
  refine ⟨measure.restrict (Icc 0 1), ⟨?_⟩, ⟨?_⟩, ?_⟩
  · simpa only [Measure.restrict_apply_univ] using hfull
  · intro point
    have hsingle : measure {point} = 0 := by
      change (stieltjes hcont hmono).measure {point} = 0
      rw [← Icc_self, stieltjes_interval, sub_self, ENNReal.ofReal_zero]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hsingle) bot_le
  · simpa only [Measure.restrict_apply_self] using hfull

theorem valuation_value {cumulative : CakeQueryModel.Point → ℝ}
    (hcont : Continuous cumulative) (hmono : Monotone cumulative)
    (hnorm : Normalized cumulative) {left right : CakeQueryModel.Point} (hle : left ≤ right) :
    (valuation hcont hmono hnorm).value left right = cumulative right - cumulative left := by
  change ((stieltjes hcont hmono).measure.restrict (Icc 0 1)).real (Icc (left : ℝ) right) = _
  rw [Measure.real, Measure.restrict_eq_self _ (Icc_subset_Icc left.property.1 right.property.2),
    stieltjes_interval, clamp_coe, clamp_coe, ENNReal.toReal_ofReal (sub_nonneg.mpr (hmono hle))]

private theorem mono_of_bounds {lower upper : ℝ} {cumulative : CakeQueryModel.Point → ℝ}
    (hlower : 0 ≤ lower) (hslope : SlopeBounds lower upper cumulative) : Monotone cumulative := by
  intro left right hle
  exact sub_nonneg.mp ((mul_nonneg hlower (sub_nonneg.mpr hle)).trans (hslope hle).1)

variable {Agent : Type*}

/-- An Eval records both endpoints; a Cut records its start and its reply if present.
The normalized value at 1 handles infeasible Cuts without any extra record. -/
def records (recorded : Agent → CakeQueryModel.Point → ℝ → Prop)
    (query : Query Agent) : query.Reply → Prop :=
  match query with
  | .eval agent left right _ => fun _ =>
      (∃ value, recorded agent left value) ∧ (∃ value, recorded agent right value)
  | .cut agent left _ => fun (reply : Option CakeQueryModel.Point) =>
      (∃ value, recorded agent left value) ∧
        ∀ right, reply = some right → ∃ value, recorded agent right value

theorem valid_of_recorded {first second : Profile Agent}
    {recorded : Agent → CakeQueryModel.Point → ℝ → Prop}
    (agrees : ∀ agent point value, recorded agent point value →
      (first agent).value 0 point = value ∧ (second agent).value 0 point = value)
    (query : Query Agent) (reply : query.Reply) (tracked : records recorded query reply)
    (valid : query.Valid first reply) : query.Valid second reply := by
  have point_eq {agent point} (ht : ∃ value, recorded agent point value) :
      (first agent).value 0 point = (second agent).value 0 point := by
    obtain ⟨value, hv⟩ := ht
    exact (agrees _ _ _ hv).1.trans (agrees _ _ _ hv).2.symm
  have interval_eq {agent} {left right : CakeQueryModel.Point} (hle : left ≤ right)
      (hl : (first agent).value 0 left = (second agent).value 0 left)
      (hr : (first agent).value 0 right = (second agent).value 0 right) :
      (first agent).value left right = (second agent).value left right := by
    linarith [(first agent).value_add left.property.1 hle,
      (second agent).value_add left.property.1 hle]
  cases query with
  | eval agent left right ordered =>
    exact valid.trans (interval_eq ordered (point_eq tracked.1) (point_eq tracked.2))
  | cut agent left amount =>
    cases reply with
    | some right =>
      exact ⟨valid.1, (interval_eq valid.1 (point_eq tracked.1)
        (point_eq (tracked.2 right rfl))).symm.trans valid.2⟩
    | none =>
      change (¬ ∃ right, IsCut first agent left amount right) at valid
      change ¬ ∃ right, IsCut second agent left amount right
      rw [Query.cut_feasible_iff] at valid ⊢
      have heq := interval_eq (right := rightEndpoint) left.property.2 (point_eq tracked.1)
        (by change (first agent).value 0 1 = (second agent).value 0 1; simp)
      exact heq ▸ valid

open CakePerturbation

private def RealBounds (lower upper : ℝ) (cumulative : ℝ → ℝ) : Prop :=
  ∀ ⦃left right : ℝ⦄, left ≤ right →
    lower * (right - left) ≤ cumulative right - cumulative left ∧
    cumulative right - cumulative left ≤ upper * (right - left)

private theorem bounds_combine {lower upper : ℝ} {f g : ℝ → ℝ}
    (combine : ℝ → ℝ → ℝ) (mono : ∀ {a b c d : ℝ}, a ≤ c → b ≤ d → combine a b ≤ combine c d)
    (translate : ∀ a b offset, combine (a + offset) (b + offset) = combine a b + offset)
    (hf : RealBounds lower upper f) (hg : RealBounds lower upper g) :
    RealBounds lower upper (fun point => combine (f point) (g point)) := by
  intro left right hle
  constructor
  · apply le_sub_iff_add_le.mpr
    rw [add_comm, ← translate]
    exact mono (by linarith [(hf hle).1]) (by linarith [(hg hle).1])
  · apply sub_le_iff_le_add.mpr
    change combine (f right) (g right) ≤ upper * (right - left) + combine (f left) (g left)
    rw [add_comm (upper * (right - left)), ← translate]
    exact mono (by linarith [(hf hle).2]) (by linarith [(hg hle).2])

private theorem finite_fit_closed {Index : Type*} [Finite Index]
    {lower upper : ℝ} (hle : lower ≤ upper) (x y : Index → ℝ) (anchor : Index)
    (ordered : ∀ first second, x first ≤ x second →
      lower * (x second - x first) ≤ y second - y first ∧
      y second - y first ≤ upper * (x second - x first)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ RealBounds lower upper f ∧ ∀ index, f (x index) = y index := by
  classical
  let := Fintype.ofFinite Index
  let wedge (index : Index) (point : ℝ) :=
    min (y index + lower * (point - x index)) (y index + upper * (point - x index))
  have affine (index : Index) (slope : ℝ) (hlo : lower ≤ slope) (hhi : slope ≤ upper) :
      RealBounds lower upper (fun point => y index + slope * (point - x index)) := by
    intro left right hpoints
    have heq : y index + slope * (right - x index) -
        (y index + slope * (left - x index)) = slope * (right - left) := by ring
    rw [heq]
    exact ⟨mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hpoints),
      mul_le_mul_of_nonneg_right hhi (sub_nonneg.mpr hpoints)⟩
  have wb (index : Index) : RealBounds lower upper (wedge index) :=
    bounds_combine min (fun h₁ h₂ => min_le_min h₁ h₂)
      (fun _ _ _ => min_add_add_right ..) (affine index lower le_rfl hle)
      (affine index upper hle le_rfl)
  have wc (index : Index) : Continuous (wedge index) := by dsimp [wedge]; fun_prop
  have we (index : Index) : wedge index (x index) = y index := by simp [wedge]
  have wu (first second : Index) : wedge first (x second) ≤ y second := by
    rcases le_total (x first) (x second) with h | h
    · exact (min_le_left _ _).trans (by linarith [(ordered first second h).1])
    · exact (min_le_right _ _).trans (by linarith [(ordered second first h).2])
  have fit (indices : Finset Index) : ∃ f : ℝ → ℝ, Continuous f ∧ RealBounds lower upper f ∧
      (∀ index ∈ indices, f (x index) = y index) ∧ ∀ index, f (x index) ≤ y index := by
    induction indices using Finset.induction_on with
    | empty => exact ⟨wedge anchor, wc _, wb _, by simp, wu _⟩
    | @insert index indices fresh ih =>
      obtain ⟨f, fc, fb, fe, fu⟩ := ih
      refine ⟨fun point => max (f point) (wedge index point), fc.max (wc _),
        bounds_combine max (fun h₁ h₂ => max_le_max h₁ h₂)
          (fun _ _ _ => max_add_add_right ..) fb (wb _), ?_,
        fun other => max_le (fu other) (wu _ other)⟩
      intro other member
      change max (f (x other)) (wedge index (x other)) = y other
      rcases Finset.mem_insert.mp member with rfl | member
      · rw [we, max_eq_right (fu other)]
      · rw [fe other member, max_eq_left (wu index other)]
  obtain ⟨f, fc, fb, fe, _⟩ := fit Finset.univ
  exact ⟨f, fc, fb, fun index => fe index (Finset.mem_univ _)⟩

/-- All ordered knot pairs retain strict slopes, and duplicate coordinates must
describe the same point. The fitted function has strict slopes everywhere. -/
theorem finite_fit {Index : Type*} [Finite Index] {lower upper : ℝ} (hlt : lower < upper)
    (x y : Index → ℝ) (anchor : Index)
    (consistent : ∀ first second, x first = x second → y first = y second)
    (strict : ∀ first second, x first < x second →
      StrictSegment lower upper (x first) (x second) (y first) (y second)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ index, f (x index) = y index) ∧
      ∀ left right, left < right → StrictSegment lower upper left right (f left) (f right) := by
  have near : ∀ᶠ margin in 𝓝 (0 : ℝ), ∀ first second, x first < x second →
      StrictSegment (lower + margin) (upper - margin) (x first) (x second) (y first) (y second) := by
    apply eventually_all.mpr
    intro first
    apply eventually_all.mpr
    intro second
    by_cases h : x first < x second
    · have ht := strict first second h
      have low : Continuous (fun margin : ℝ => (lower + margin) * (x second - x first)) := by fun_prop
      have high : Continuous (fun margin : ℝ => (upper - margin) * (x second - x first)) := by fun_prop
      have lmem : ∀ᶠ margin in 𝓝 (0 : ℝ),
          (lower + margin) * (x second - x first) < y second - y first :=
        IsOpen.mem_nhds (isOpen_lt low continuous_const) (by simpa using ht.2.1)
      have hmem : ∀ᶠ margin in 𝓝 (0 : ℝ),
          y second - y first < (upper - margin) * (x second - x first) :=
        IsOpen.mem_nhds (isOpen_lt continuous_const high) (by simpa using ht.2.2)
      filter_upwards [lmem, hmem] with margin hlo hhi using fun _ => ⟨h, hlo, hhi⟩
    · simp [h]
  obtain ⟨margin, mpos, msmall, keep, _⟩ := exists_small_avoiding
    (ι := Empty) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    (fun e => e.elim) near (half_pos (sub_pos.mpr hlt))
  obtain ⟨f, fc, fb, fe⟩ := finite_fit_closed (by linarith : lower + margin ≤ upper - margin)
    x y anchor (fun first second ordered => by
      rcases lt_or_eq_of_le ordered with ho | he
      · exact ⟨(keep first second ho).2.1.le, (keep first second ho).2.2.le⟩
      · simp [he, consistent first second he])
  refine ⟨f, fc, fe, fun left right ho => ⟨ho, ?_, ?_⟩⟩
  · exact (mul_lt_mul_of_pos_right (by linarith : lower < lower + margin)
      (sub_pos.mpr ho)).trans_le (fb ho.le).1
  · exact (fb ho.le).2.trans_lt (mul_lt_mul_of_pos_right
      (by linarith : upper - margin < upper) (sub_pos.mpr ho))

/-- Physical coordinate on a fixed block; the second copy reverses orientation. -/
noncomputable def physical (copy : Fin 2) (left right localPoint : ℝ) : ℝ :=
  if copy = 0 then left + (right - left) * localPoint else right - (right - left) * localPoint

theorem physical_injective (copy : Fin 2) {left right : ℝ} (ordered : left < right) :
    Function.Injective (physical copy left right) := by
  intro first second heq
  have width : right - left ≠ 0 := (sub_pos.mpr ordered).ne'
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (right - left) * (first - second) = 0 by
    unfold physical at heq
    split at heq <;> linarith [heq])).resolve_left width

/-- Realize one finite copy ledger after a displacement. The grid contains all
hidden knots; every recorded knot is fixed. The finite avoidance list can mix
horizontal query or output coordinates with inverse-query ordinates. -/
theorem exists_displaced_realization {Index Avoid : Type*} [Finite Index] [Finite Avoid]
    {lower upper target limit : ℝ} (hlo : 0 < lower) (hhi : lower < upper) (hlimit : 0 < limit)
    (abscissa : Fin 5 → ℝ) (ordinate : Fin 4 → Fin 5 → ℝ)
    (horizontal : Fin 5 → ℝ) (vertical : Fin 4 → ℝ)
    (grid : Fin 4 → Index → Knot) (hidden : Fin 5 → Index)
    (hhidden : ∀ row cut, grid row (hidden cut) = .hidden row cut)
    (firstX : abscissa 0 = 0) (lastX : abscissa 4 = 1)
    (firstY : ∀ row, ordinate row 0 = 0) (lastY : ∀ row, ordinate row 4 = 1)
    (inRange : ∀ row index, ((grid row index).position abscissa ordinate).1 ∈ Icc (0 : ℝ) 1)
    (distinct : ∀ row first second,
      ((grid row first).position abscissa ordinate).1 =
        ((grid row second).position abscissa ordinate).1 → grid row first = grid row second)
    (strict : ∀ row first second,
      ((grid row first).position abscissa ordinate).1 <
        ((grid row second).position abscissa ordinate).1 →
      StrictSegment lower upper ((grid row first).position abscissa ordinate).1
        ((grid row second).position abscissa ordinate).1
        ((grid row first).position abscissa ordinate).2 ((grid row second).position abscissa ordinate).2)
    (favorites : FavoriteMasses target (pieceMass ordinate))
    (avoid : Avoid → Knot) (inverse : Avoid → Bool) (forbidden : Avoid → ℝ)
    (moving : ∀ index, (if inverse index then ((avoid index).velocity horizontal vertical).2
      else ((avoid index).velocity horizontal vertical).1) ≠ 0) :
    ∃ parameter, 0 < parameter ∧ parameter < limit ∧
      FavoriteMasses target (pieceMass (moveOrdinates ordinate vertical parameter)) ∧
      (∀ index, (if inverse index then ((avoid index).move abscissa ordinate horizontal vertical parameter).2
        else ((avoid index).move abscissa ordinate horizontal vertical parameter).1) ≠ forbidden index) ∧
      ∃ f : Fin 4 → ℝ → ℝ,
        (∀ row, Continuous (f row) ∧ StrictMono (f row) ∧ f row 0 = 0 ∧ f row 1 = 1 ∧
          ∀ left right, left < right → StrictSegment lower upper left right (f row left) (f row right)) ∧
        ∀ row index, let point := (grid row index).move abscissa ordinate horizontal vertical parameter
          point.1 ∈ Icc (0 : ℝ) 1 ∧ f row point.1 = point.2 := by
  let base (row : Fin 4) (index : Index) := (grid row index).position abscissa ordinate
  let Pair := { triple : Fin 4 × Index × Index // (base triple.1 triple.2.1).1 < (base triple.1 triple.2.2).1 }
  have : Finite Pair := by dsimp [Pair]; infer_instance
  obtain ⟨parameter, hpos, hsmall, hfav, keep, haway⟩ := exists_ledger_move hlimit
    abscissa ordinate horizontal vertical
    (fun index : Pair => grid index.val.1 index.val.2.1)
    (fun index : Pair => grid index.val.1 index.val.2.2) avoid inverse forbidden
    (fun index => strict _ _ _ index.property) favorites moving
  let moved (row : Fin 4) (index : Index) :=
    (grid row index).move abscissa ordinate horizontal vertical parameter
  have good row first second (h : (base row first).1 < (base row second).1) :
      StrictSegment lower upper (moved row first).1 (moved row second).1
        (moved row first).2 (moved row second).2 := keep ⟨(row, first, second), h⟩
  have same row first second (h : (base row first).1 = (base row second).1) :
      moved row first = moved row second := by
    dsimp [moved]
    rw [distinct row first second h]
  have order row first second (h : (moved row first).1 < (moved row second).1) :
      (base row first).1 < (base row second).1 := by
    rcases lt_trichotomy (base row first).1 (base row second).1 with ho | he | ho
    · exact ho
    · rw [same row first second he] at h
      exact (lt_irrefl _ h).elim
    · exact ((good row second first ho).1.not_gt h).elim
  have ends₀ row : moved row (hidden 0) = (0, 0) := by
    simp [moved, hhidden, Knot.move, Knot.position, Knot.velocity, firstX, firstY,
      (ordinateDirection_spec.1 row).1]
  have ends₁ row : moved row (hidden 4) = (1, 1) := by
    simp [moved, hhidden, Knot.move, Knot.position, Knot.velocity, lastX, lastY,
      (ordinateDirection_spec.1 row).2]
  have weakOrder row first second (h : (base row first).1 ≤ (base row second).1) :
      (moved row first).1 ≤ (moved row second).1 := by
    rcases lt_or_eq_of_le h with ho | he
    · exact (good row first second ho).1.le
    · rw [same row first second he]
  have range row index : (moved row index).1 ∈ Icc (0 : ℝ) 1 := by
    have base₀ : (base row (hidden 0)).1 = 0 := by simp [base, hhidden, Knot.position, firstX]
    have base₁ : (base row (hidden 4)).1 = 1 := by simp [base, hhidden, Knot.position, lastX]
    have lower := weakOrder row (hidden 0) index (by rw [base₀]; exact (inRange row index).1)
    have upper := weakOrder row index (hidden 4) (by rw [base₁]; exact (inRange row index).2)
    exact ⟨by simpa only [ends₀ row] using lower, by simpa only [ends₁ row] using upper⟩
  have fit (row : Fin 4) := finite_fit hhi (fun index => (moved row index).1)
    (fun index => (moved row index).2) (hidden 0)
    (fun first second equal => by
      rcases lt_trichotomy (base row first).1 (base row second).1 with ho | he | ho
      · exact ((good row first second ho).1.ne equal).elim
      · exact congrArg Prod.snd (same row first second he)
      · exact ((good row second first ho).1.ne equal.symm).elim)
    (fun first second ho => good row first second (order row first second ho))
  choose f continuous fits bounds using fit
  refine ⟨parameter, hpos, hsmall, hfav, haway, f, fun row => ?_,
    fun row index => ⟨range row index, fits row index⟩⟩
  refine ⟨continuous row, fun left right ho => sub_pos.mp ?_, ?_, ?_, bounds row⟩
  · exact (mul_pos hlo (sub_pos.mpr ho)).trans (bounds row left right ho).2.1
  · simpa only [ends₀ row] using fits row (hidden 0)
  · simpa only [ends₁ row] using fits row (hidden 4)

private theorem clamp_continuous : Continuous clamp := by
  apply Continuous.subtype_mk
  exact continuous_const.max (continuous_const.min continuous_id)

private theorem clamp_monotone : Monotone clamp :=
  fun _ _ hle => max_le_max_left _ (min_le_min_left _ hle)

private theorem clamp_below {point : ℝ} (hle : point ≤ 0) : clamp point = leftEndpoint := by
  apply Subtype.ext
  exact max_eq_left ((min_le_right 1 point).trans hle)

private theorem clamp_above {point : ℝ} (hle : 1 ≤ point) : clamp point = rightEndpoint := by
  apply Subtype.ext
  change max 0 (min 1 point) = 1
  rw [min_eq_left hle, max_eq_right zero_le_one]

/-- The endpoints of a block in physical, left-to-right order. -/
structure HBlock where
  left : ℝ
  right : ℝ
  ordered : left < right
  inside_left : 0 ≤ left
  inside_right : right ≤ 1

noncomputable def HBlock.coordinate (block : HBlock) (copy : Fin 2) (point : ℝ) : CakeQueryModel.Point :=
  if copy = 0 then clamp ((point - block.left) / (block.right - block.left))
  else clamp ((block.right - point) / (block.right - block.left))

theorem HBlock.coordinate_physical (block : HBlock) (copy : Fin 2) (point : CakeQueryModel.Point) :
    block.coordinate copy (physical copy block.left block.right point) = point := by
  have width : block.right - block.left ≠ 0 := (sub_pos.mpr block.ordered).ne'
  by_cases hc : copy = 0
  · simp only [HBlock.coordinate, physical, ite_eq_left hc]
    rw [show (block.left + (block.right - block.left) * (point : ℝ) - block.left) /
      (block.right - block.left) = (point : ℝ) by field_simp; ring]
    exact clamp_coe point
  · simp only [HBlock.coordinate, physical, ite_eq_right hc]
    rw [show (block.right - (block.right - (block.right - block.left) * (point : ℝ))) /
      (block.right - block.left) = (point : ℝ) by field_simp; ring]
    exact clamp_coe point

theorem HBlock.physical_ne_of_coordinate_ne (block : HBlock) (copy : Fin 2)
    (point : CakeQueryModel.Point) {endpoint : ℝ}
    (avoids : point ≠ block.coordinate copy endpoint) :
    physical copy block.left block.right point ≠ endpoint := by
  intro equal
  apply avoids
  rw [← equal, HBlock.coordinate_physical]

noncomputable def HBlock.cdf (block : HBlock) (copy : Fin 2)
    (f : CakeQueryModel.Point → ℝ) (point : CakeQueryModel.Point) : ℝ :=
  if copy = 0 then f (block.coordinate copy point) else 1 - f (block.coordinate copy point)

private theorem HBlock.cdf_properties (block : HBlock) (copy : Fin 2)
    {f : CakeQueryModel.Point → ℝ} (fc : Continuous f) (fm : Monotone f) (fnorm : Normalized f) :
    Continuous (block.cdf copy f) ∧ Monotone (block.cdf copy f) ∧ Normalized (block.cdf copy f) := by
  have width : 0 < block.right - block.left := sub_pos.mpr block.ordered
  by_cases hc : copy = 0
  · have formula : block.cdf copy f = fun point : CakeQueryModel.Point =>
        f (clamp (((point : ℝ) - block.left) / (block.right - block.left))) := by
      funext point
      simp only [HBlock.cdf, HBlock.coordinate, ite_eq_left hc]
    rw [formula]
    refine ⟨fc.comp (clamp_continuous.comp (by fun_prop)), ?_, ?_, ?_⟩
    · intro left right hle
      have realOrder : (left : ℝ) ≤ (right : ℝ) := hle
      exact fm (clamp_monotone (div_le_div_of_nonneg_right
        (sub_le_sub_right realOrder block.left) width.le))
    · change f (clamp ((0 - block.left) / (block.right - block.left))) = 0
      rw [clamp_below (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr block.inside_left) width.le), fnorm.1]
    · change f (clamp ((1 - block.left) / (block.right - block.left))) = 1
      rw [clamp_above ((one_le_div width).2 (by linarith [block.inside_right])), fnorm.2]
  · have formula : block.cdf copy f = fun point : CakeQueryModel.Point =>
        1 - f (clamp ((block.right - (point : ℝ)) / (block.right - block.left))) := by
      funext point
      simp only [HBlock.cdf, HBlock.coordinate, ite_eq_right hc]
    rw [formula]
    refine ⟨continuous_const.sub (fc.comp (clamp_continuous.comp (by fun_prop))), ?_, ?_, ?_⟩
    · intro left right hle
      have realOrder : (left : ℝ) ≤ (right : ℝ) := hle
      exact sub_le_sub_left (fm (clamp_monotone
        (div_le_div_of_nonneg_right (sub_le_sub_left realOrder block.right) width.le))) _
    · change 1 - f (clamp ((block.right - 0) / (block.right - block.left))) = 0
      rw [clamp_above ((one_le_div width).2 (by linarith [block.inside_left])), fnorm.2, sub_self]
    · change 1 - f (clamp ((block.right - 1) / (block.right - block.left))) = 1
      rw [clamp_below (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr block.inside_right) width.le),
        fnorm.1, sub_zero]

abbrev Row := Fin 2 × Fin 4
abbrev RigidAgent := Fin 2 × (Fin 4 ⊕ Fin 4)
abbrev LocalCdfs := Row → CakeQueryModel.Point → ℝ

/-- The fixed parts of the two copies. `band` is the normalized CDF of the three
B bands, and `auxiliary` consists of the fixed F, E, B, B valuations in each copy. -/
structure FixedCopies where
  block : Fin 2 → HBlock
  band : Fin 2 → CakeQueryModel.Point → ℝ
  band_continuous : ∀ copy, Continuous (band copy)
  band_monotone : ∀ copy, Monotone (band copy)
  band_normalized : ∀ copy, Normalized (band copy)
  auxiliary : Fin 2 → Fin 4 → Valuation

private noncomputable def HBlock.slice (block : HBlock) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (horder : lo < hi) (hhi : hi ≤ 1) : HBlock := by
  have width : 0 < block.right - block.left := sub_pos.mpr block.ordered
  refine ⟨block.left + (block.right - block.left) * lo,
    block.left + (block.right - block.left) * hi, ?_, ?_, ?_⟩
  · linarith [mul_lt_mul_of_pos_left horder width]
  · linarith [mul_nonneg width.le hlo, block.inside_left]
  · nlinarith [mul_nonneg width.le (sub_nonneg.mpr hhi), block.inside_right]

private noncomputable def HBlock.orientedSlice (block : HBlock) (copy : Fin 2) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (horder : lo < hi) (hhi : hi ≤ 1) : HBlock :=
  if copy = 0 then block.slice hlo horder hhi
  else block.slice (sub_nonneg.mpr hhi) (sub_lt_sub_left horder 1) (by linarith)

private noncomputable def HBlock.uniformCdf (block : HBlock) : CakeQueryModel.Point → ℝ :=
  block.cdf 0 Subtype.val

private theorem HBlock.uniformCdf_properties (block : HBlock) :
    Continuous block.uniformCdf ∧ Monotone block.uniformCdf ∧ Normalized block.uniformCdf :=
  block.cdf_properties 0 continuous_subtype_val (fun _ _ ordered => ordered) ⟨rfl, rfl⟩

private noncomputable def HBlock.uniformValuation (block : HBlock) : Valuation :=
  valuation block.uniformCdf_properties.1 block.uniformCdf_properties.2.1 block.uniformCdf_properties.2.2

private noncomputable def meanCdf (first second third : HBlock) (point : CakeQueryModel.Point) : ℝ :=
  (first.uniformCdf point + second.uniformCdf point + third.uniformCdf point) / 3

private theorem meanCdf_properties (first second third : HBlock) :
    Continuous (meanCdf first second third) ∧ Monotone (meanCdf first second third) ∧
      Normalized (meanCdf first second third) := by
  obtain ⟨firstC, firstM, firstN⟩ := first.uniformCdf_properties
  obtain ⟨secondC, secondM, secondN⟩ := second.uniformCdf_properties
  obtain ⟨thirdC, thirdM, thirdN⟩ := third.uniformCdf_properties
  refine ⟨((firstC.add secondC).add thirdC).div_const _, ?_, ?_, ?_⟩
  · intro left right ordered
    exact div_le_div_of_nonneg_right
      (add_le_add (add_le_add (firstM ordered) (secondM ordered)) (thirdM ordered)) (by norm_num)
  · simp [meanCdf, firstN.1, secondN.1, thirdN.1]
  · norm_num [meanCdf, firstN.2, secondN.2, thirdN.2]

/-- Build the fixed components from blocks given in local order H, F, B, E. -/
noncomputable def FixedCopies.ofBlocks (blocks : Fin 2 → Fin 4 → HBlock) : FixedCopies := by
  let bandCdf (copy : Fin 2) := meanCdf
    ((blocks copy 2).orientedSlice copy (lo := 4 / 100) (hi := 6 / 100) (by norm_num) (by norm_num) (by norm_num))
    ((blocks copy 2).orientedSlice copy (lo := 44 / 100) (hi := 46 / 100) (by norm_num) (by norm_num) (by norm_num))
    ((blocks copy 2).orientedSlice copy (lo := 94 / 100) (hi := 96 / 100) (by norm_num) (by norm_num) (by norm_num))
  have properties (copy : Fin 2) : Continuous (bandCdf copy) ∧ Monotone (bandCdf copy) ∧
      Normalized (bandCdf copy) := meanCdf_properties _ _ _
  let support : Fin 4 → Fin 4 := ![1, 3, 2, 2]
  exact ⟨fun copy => blocks copy 0, bandCdf, fun copy => (properties copy).1,
    fun copy => (properties copy).2.1, fun copy => (properties copy).2.2,
    fun copy agent => (blocks copy (support agent)).uniformValuation⟩

private noncomputable def prefixBlock {width : ℝ} (positive : 0 < width) (full : 8 * width ≤ 1)
    (index : Fin 8) : HBlock := by
  have indexBound : index.val ≤ 7 := by have := index.isLt; omega
  have bound : (index.val : ℝ) ≤ 7 := by exact_mod_cast indexBound
  refine ⟨(index.val : ℝ) * width, ((index.val : ℝ) + 1) * width, ?_, by positivity, ?_⟩
  · exact mul_lt_mul_of_pos_right (by linarith) positive
  · exact (mul_le_mul_of_nonneg_right (by linarith : (index.val : ℝ) + 1 ≤ 8) positive.le).trans full

/-- Equal-width blocks in the physical order H, F, B, E, E, B, F, H. -/
noncomputable def FixedCopies.prefix {extent : ℝ} (positive : 0 < extent) (full : extent ≤ 1) : FixedCopies :=
  FixedCopies.ofBlocks (fun copy localBlock =>
    prefixBlock (width := extent / 8) (by positivity) (by linarith)
      ⟨if copy = 0 then localBlock.val else 7 - localBlock.val, by
        have bounded := localBlock.isLt
        split <;> omega⟩)

private noncomputable def extra (row : Fin 4) : ℝ :=
  if row = 1 then 3 * (1 / 4 + 1 / 10000) else 0

private theorem extra_nonneg (row : Fin 4) : 0 ≤ extra row := by
  unfold extra
  split <;> norm_num

noncomputable def FixedCopies.cdf (fixed : FixedCopies) (f : LocalCdfs) (copy : Fin 2)
    (row : Fin 4) (point : CakeQueryModel.Point) : ℝ :=
  ((fixed.block copy).cdf copy (f (copy, row)) point + extra row * fixed.band copy point) /
    (1 + extra row)

private theorem FixedCopies.cdf_properties (fixed : FixedCopies) (f : LocalCdfs)
    (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row))
    (fnorm : ∀ row, Normalized (f row)) (copy : Fin 2) (row : Fin 4) :
    Continuous (fixed.cdf f copy row) ∧ Monotone (fixed.cdf f copy row) ∧
      Normalized (fixed.cdf f copy row) := by
  obtain ⟨hc, hm, hn⟩ := (fixed.block copy).cdf_properties copy (fc _) (fm _) (fnorm _)
  have denom : 0 < 1 + extra row := by linarith [extra_nonneg row]
  refine ⟨(hc.add (continuous_const.mul (fixed.band_continuous copy))).div_const _, ?_, ?_, ?_⟩
  · intro left right hle
    exact div_le_div_of_nonneg_right
      (add_le_add (hm hle) (mul_le_mul_of_nonneg_left (fixed.band_monotone copy hle) (extra_nonneg row))) denom.le
  · simp [FixedCopies.cdf, hn.1, (fixed.band_normalized copy).1]
  · simp [FixedCopies.cdf, hn.2, (fixed.band_normalized copy).2, denom.ne']

/-- Realize the eight moving local CDFs as a sixteen-agent physical profile. -/
noncomputable def FixedCopies.profile (fixed : FixedCopies) (f : LocalCdfs)
    (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row))
    (fnorm : ∀ row, Normalized (f row)) : Profile RigidAgent := fun (copy, agent) =>
  match agent with
  | .inl row =>
    let h := fixed.cdf_properties f fc fm fnorm copy row
    valuation h.1 h.2.1 h.2.2
  | .inr auxiliary => fixed.auxiliary copy auxiliary

theorem FixedCopies.profile_cumulative (fixed : FixedCopies) (f : LocalCdfs)
    (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row))
    (fnorm : ∀ row, Normalized (f row)) (copy : Fin 2) (row : Fin 4)
    (point : CakeQueryModel.Point) :
    (fixed.profile f fc fm fnorm (copy, .inl row)).value 0 point = fixed.cdf f copy row point := by
  let h := fixed.cdf_properties f fc fm fnorm copy row
  change (valuation h.1 h.2.1 h.2.2).value (leftEndpoint : ℝ) point = _
  rw [valuation_value h.1 h.2.1 h.2.2 (show leftEndpoint ≤ point from point.property.1), h.2.2.1, sub_zero]

def FixedCopies.tracks (fixed : FixedCopies) (recorded : Row → CakeQueryModel.Point → ℝ → Prop)
    (agent : RigidAgent) (point : CakeQueryModel.Point) : Prop :=
  match agent with
  | (copy, .inl row) => ∃ value, recorded (copy, row) ((fixed.block copy).coordinate copy point) value
  | (_, .inr _) => True

theorem FixedCopies.legal_of_tracked (fixed : FixedCopies) {f g : LocalCdfs}
    (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row)) (fnorm : ∀ row, Normalized (f row))
    (gc : ∀ row, Continuous (g row)) (gm : ∀ row, Monotone (g row)) (gnorm : ∀ row, Normalized (g row))
    {recorded : Row → CakeQueryModel.Point → ℝ → Prop}
    (agree : ∀ row point value, recorded row point value → f row point = value ∧ g row point = value)
    {history : History RigidAgent}
    (tracked : ∀ entry ∈ history, records (fun agent point _ => fixed.tracks recorded agent point) entry.1 entry.2)
    (legal : CakeAdversaryAssembly.Legal (fixed.profile f fc fm fnorm) history) :
    CakeAdversaryAssembly.Legal (fixed.profile g gc gm gnorm) history := by
  let first := fixed.profile f fc fm fnorm
  let second := fixed.profile g gc gm gnorm
  have same (agent : RigidAgent) (point : CakeQueryModel.Point) (ht : fixed.tracks recorded agent point) :
      (first agent).value 0 point = (second agent).value 0 point := by
    rcases agent with ⟨copy, row | aux⟩
    · obtain ⟨value, member⟩ := ht
      have heq := (agree _ _ _ member).1.trans (agree _ _ _ member).2.symm
      simp only [first, second, fixed.profile_cumulative, FixedCopies.cdf, HBlock.cdf, heq]
    · rfl
  let keep (agent : RigidAgent) (point : CakeQueryModel.Point) (value : ℝ) :=
    fixed.tracks recorded agent point ∧ (first agent).value 0 point = value
  intro entry member
  apply valid_of_recorded (first := first) (second := second) (recorded := keep) _ _ _ _ (legal entry member)
  · intro agent point value ht
    exact ⟨ht.2, (same agent point ht.1).symm.trans ht.2⟩
  · obtain ⟨query, reply⟩ := entry
    have h := tracked ⟨query, reply⟩ member
    have pick (agent : RigidAgent) (point : CakeQueryModel.Point)
        (ht : ∃ value : ℝ, fixed.tracks recorded agent point) : ∃ value, keep agent point value :=
      ⟨_, ht.choose_spec, rfl⟩
    cases query with
    | eval agent left right _ => exact ⟨pick _ _ h.1, pick _ _ h.2⟩
    | cut agent left _ => exact ⟨pick _ _ h.1, fun right eq => pick _ _ (h.2 right eq)⟩

/-- A limit profile realizes all tracked stage histories. The per-stage record
predicates need not have a common stabilization time. -/
theorem FixedCopies.exists_limit_realization (fixed : FixedCopies) {lower upper : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (stage : ℕ → LocalCdfs)
    (fc : ∀ step row, Continuous (stage step row))
    (fnorm : ∀ step row, Normalized (stage step row))
    (fslope : ∀ step row, SlopeBounds lower upper (stage step row))
    (history : ℕ → History RigidAgent)
    (recorded : ℕ → Row → CakeQueryModel.Point → ℝ → Prop)
    (atStage : ∀ step row point value, recorded step row point value → stage step row point = value)
    (stable : ∀ step row point value, recorded step row point value →
      ∀ᶠ later in atTop, stage later row point = value)
    (tracked : ∀ step, ∀ entry ∈ history step,
      records (fun agent point _ => fixed.tracks (recorded step) agent point) entry.1 entry.2)
    (legal : ∀ step, CakeAdversaryAssembly.Legal
      (fixed.profile (stage step) (fc step) (fun row => mono_of_bounds hlower.le (fslope step row)) (fnorm step))
      (history step)) :
    ∃ (profile : Profile RigidAgent) (cumulative : LocalCdfs),
      (∀ row, Continuous (cumulative row) ∧ Normalized (cumulative row) ∧
        SlopeBounds lower upper (cumulative row)) ∧
      (∀ step row point value, recorded step row point value → cumulative row point = value) ∧
      (∀ copy row (point : CakeQueryModel.Point),
        (profile (copy, .inl row)).value 0 point = fixed.cdf cumulative copy row point) ∧
      ∀ step, CakeAdversaryAssembly.Legal profile (history step) := by
  obtain ⟨_, limit, _, _, props, keep, _⟩ := exists_transcript_limit hlower hupper stage fnorm fslope
    (fun row point value => ∃ step, recorded step row point value)
    (fun row point value ⟨step, member⟩ => stable step row point value member)
  let f : LocalCdfs := fun row point => limit point row
  have lc (row : Row) : Continuous (f row) := (continuous_apply row).comp limit.continuous
  have lm (row : Row) : Monotone (f row) := mono_of_bounds hlower.le (props row).2
  have ln (row : Row) : Normalized (f row) := (props row).1
  refine ⟨fixed.profile f lc lm ln, f, fun row => ⟨lc row, props row⟩,
    fun step row point value member => keep row point value ⟨step, member⟩,
    fixed.profile_cumulative f lc lm ln, ?_⟩
  intro step
  exact fixed.legal_of_tracked (fc step) (fun row => mono_of_bounds hlower.le (fslope step row))
    (fnorm step) lc lm ln
    (fun row point value member => ⟨atStage step row point value member, keep row point value ⟨step, member⟩⟩)
    (tracked step) (legal step)


end FairDivision.BF.Addendum.CakeRigidMeasureLedger
