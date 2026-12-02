import FairDivision.Cake.Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-! # Interval masses and feasible cuts for finite atomless cake measures -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake

open MeasureTheory Set

namespace CakeMeasure

@[simp]
theorem eval_self (μ : CakeMeasure) (a : Point) : μ.eval a a = 0 := by
  simp [CakeMeasure.eval, Measure.real]

theorem monotone_eval_right (μ : CakeMeasure) (a : Point) : Monotone (μ.eval a) :=
  fun _ _ h => measureReal_mono (Icc_subset_Icc_right h)

theorem eval_add (μ : CakeMeasure) {a x b : Point} (hax : a ≤ x) (hxb : x ≤ b) :
    μ.eval a x + μ.eval x b = μ.eval a b := by
  have hd : Disjoint (Icc a x) (Ioc x b) :=
    disjoint_left.2 fun _ hz hz' => (not_lt_of_ge hz.2) hz'.1
  change μ.measure.real (Icc a x) + μ.measure.real (Icc x b) = μ.measure.real (Icc a b)
  rw [← measureReal_congr (Ioc_ae_eq_Icc (μ := μ.measure) (a := x) (b := b)),
    ← measureReal_union hd measurableSet_Ioc, Icc_union_Ioc_eq_Icc hax hxb]

private theorem continuous_from_zero (μ : CakeMeasure) : Continuous (μ.eval 0) := by
  let f : Point → ℝ := Subtype.val
  let ν := μ.measure.map f
  have hf : Measurable f := continuous_subtype_val.measurable
  let : IsFiniteMeasure ν := μ.measure.isFiniteMeasure_map f
  let : NullSingletonClass ν := ⟨fun r => by
    change (μ.measure.map f) {r} = 0
    rw [Measure.map_apply hf (measurableSet_singleton r)]
    exact (Set.subsingleton_singleton.preimage
      (show Function.Injective f from Subtype.val_injective)).measure_zero μ.measure
  ⟩
  have hF : ContinuousOn (fun x => ν.real (Icc 0 x)) (Icc 0 1) := by
    simpa only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one] using
      (intervalIntegral.continuousOn_primitive_Icc (a := (0 : ℝ)) (b := 1) (μ := ν)
        (integrable_const (1 : ℝ)).integrableOn)
  refine (hF.comp_continuous (f := f) continuous_subtype_val (fun x => x.property)).congr
    fun x => ?_
  change (ν (Icc 0 (x : ℝ))).toReal = (μ.measure (Icc 0 x)).toReal
  rw [Measure.map_apply hf measurableSet_Icc]
  rfl

private theorem eval_eq_max_sub (μ : CakeMeasure) (a b : Point) :
    μ.eval a b = max 0 (μ.eval 0 b - μ.eval 0 a) := by
  by_cases hab : a ≤ b
  · have h : μ.eval 0 a + μ.eval a b = μ.eval 0 b := μ.eval_add bot_le hab
    have hle : μ.eval 0 a ≤ μ.eval 0 b := μ.monotone_eval_right 0 hab
    rw [max_eq_right (sub_nonneg.mpr hle), ← h, add_sub_cancel_left]
  · have hle : μ.eval 0 b ≤ μ.eval 0 a := μ.monotone_eval_right 0 (le_of_not_ge hab)
    rw [max_eq_left (sub_nonpos.mpr hle)]
    simp [CakeMeasure.eval, Icc_eq_empty hab]

end CakeMeasure

namespace Replay

/-- Joint continuity holds also across the diagonal and for reversed endpoints. -/
theorem continuous_eval (μ : CakeMeasure) :
    Continuous (fun xy : Point × Point => μ.eval xy.1 xy.2) := by
  have h := μ.continuous_from_zero
  exact (continuous_const.max ((h.comp continuous_snd).sub (h.comp continuous_fst))).congr
    fun xy => (μ.eval_eq_max_sub xy.1 xy.2).symm

end Replay

namespace CakeMeasure

theorem continuous_cumulative (μ : CakeMeasure) (a : Point) : Continuous (μ.eval a) :=
  (Replay.continuous_eval μ).comp (continuous_const.prodMk continuous_id)

/-- Any nonnegative amount bounded by a span's mass can be cut within the span. -/
theorem exists_eval_eq (μ : CakeMeasure) {a b : Point} (hab : a ≤ b)
    {r : ℝ} (hr : 0 ≤ r) (hrb : r ≤ μ.eval a b) :
    ∃ x ∈ Icc a b, μ.eval a x = r := by
  exact intermediate_value_Icc hab (μ.continuous_cumulative a).continuousOn
    ⟨by simpa only [eval_self] using hr, hrb⟩

end CakeMeasure

namespace Replay

theorem feasible_iff_exists_answer {n : ℕ} (profile : Profile n) (q : CutQuery n) :
    q.Feasible profile ↔ ∃ y : Point, q.Answers profile y := by
  constructor
  · intro h
    obtain ⟨y, hy, hval⟩ := (profile q.1).exists_eval_eq (b := 1) le_top h.1 h.2
    exact ⟨y, hy.1, hval⟩
  · rintro ⟨y, _, hy⟩
    change (profile q.1).eval q.2.1 y = q.2.2 at hy
    rw [CutQuery.Feasible, ← hy]
    exact ⟨measureReal_nonneg, (profile q.1).monotone_eval_right q.2.1 le_top⟩

end Replay
end FairDivision.Cake
