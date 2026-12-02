import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Atomless probability valuations on the unit cake. -/

set_option autoImplicit false

namespace FairDivision.Cake

open MeasureTheory Set

abbrev Point := Set.Icc (0 : ℝ) 1

def length (left right : ℝ) : ℝ := right - left

/-- A Borel probability measure concentrated on the cake, with no point masses. -/
structure Valuation where
  measure : Measure ℝ
  probability : IsProbabilityMeasure measure
  atomless : NullSingletonClass measure
  full : measure (Icc 0 1) = 1

attribute [instance] Valuation.probability Valuation.atomless

abbrev Profile (Agent : Type*) := Agent → Valuation

namespace Valuation

noncomputable def value (valuation : Valuation) (left right : ℝ) : ℝ :=
  valuation.measure.real (Icc left right)

theorem value_nonneg (valuation : Valuation) (left right : ℝ) :
    0 ≤ valuation.value left right := ENNReal.toReal_nonneg

@[simp] theorem value_self (valuation : Valuation) (point : ℝ) :
    valuation.value point point = 0 := by
  simp [value, Measure.real, measure_singleton]

@[simp] theorem value_cake (valuation : Valuation) : valuation.value 0 1 = 1 := by
  simp [value, Measure.real, valuation.full]

theorem value_mono (valuation : Valuation) {left right innerLeft innerRight : ℝ}
    (hle : left ≤ innerLeft) (hre : innerRight ≤ right) :
    valuation.value innerLeft innerRight ≤ valuation.value left right :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Icc_subset_Icc hle hre))

private theorem integral_one (valuation : Valuation) {left right : ℝ} :
    (∫ _ in Icc left right, (1 : ℝ) ∂valuation.measure) = valuation.value left right := by
  simp [integral_const, measureReal_restrict_apply, value]

theorem value_add (valuation : Valuation) {left mid right : ℝ}
    (hlm : left ≤ mid) (hmr : mid ≤ right) :
    valuation.value left mid + valuation.value mid right = valuation.value left right := by
  have intervalMass {start finish : ℝ} (ordered : start ≤ finish) :
      (∫ _ in start..finish, (1 : ℝ) ∂valuation.measure) = valuation.value start finish := by
    rw [intervalIntegral.integral_of_le ordered, ← integral_Icc_eq_integral_Ioc, integral_one]
  simpa only [intervalMass hlm, intervalMass hmr, intervalMass (hlm.trans hmr)] using
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_const (μ := valuation.measure) (c := (1 : ℝ)) (a := left) (b := mid))
      (intervalIntegrable_const (μ := valuation.measure) (c := (1 : ℝ)) (a := mid) (b := right)))

theorem continuousOn_cumulative (valuation : Valuation) (left right : ℝ) :
    ContinuousOn (valuation.value left) (Icc left right) := by
  simpa only [integral_one] using
    (intervalIntegral.continuousOn_primitive_Icc
      (a := left) (b := right) (μ := valuation.measure)
      (integrable_const (1 : ℝ)).integrableOn)

theorem continuousOn_reverse (valuation : Valuation) (left right : ℝ) :
    ContinuousOn (fun point => valuation.value point right) (Icc left right) := by
  have constant : ContinuousOn (fun _ : ℝ => valuation.value left right) (Icc left right) :=
    continuousOn_const
  refine (constant.sub (valuation.continuousOn_cumulative left right)).congr ?_
  intro point mem
  change valuation.value point right = valuation.value left right - valuation.value left point
  have hadd := valuation.value_add mem.1 mem.2
  linarith

theorem cut_exists (valuation : Valuation) {left right amount : ℝ} (ordered : left ≤ right)
    (nonneg : 0 ≤ amount) (available : amount ≤ valuation.value left right) :
    ∃ point ∈ Icc left right, valuation.value left point = amount := by
  apply intermediate_value_Icc ordered (valuation.continuousOn_cumulative left right)
  exact ⟨by simpa using nonneg, available⟩

theorem reverse_cut_exists (valuation : Valuation) {left right amount : ℝ}
    (ordered : left ≤ right) (nonneg : 0 ≤ amount)
    (available : amount ≤ valuation.value left right) :
    ∃ point ∈ Icc left right, valuation.value point right = amount := by
  apply intermediate_value_Icc' ordered (valuation.continuousOn_reverse left right)
  exact ⟨by simpa using nonneg, available⟩

end Valuation

end FairDivision.Cake
