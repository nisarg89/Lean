import FairDivision.Cake.Model

/-! A nonatomic uniform measure of specified mass on a unit-interval subinterval. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.UniformInterval

open MeasureTheory Set
open scoped ENNReal

def uniformMass (a b : Point) (m : ℝ) : Measure Point :=
  ENNReal.ofReal (m / (b.val - a.val)) • volume.restrict (Icc a b)

instance uniformMass_finite (a b : Point) (m : ℝ) :
    IsFiniteMeasure (uniformMass a b m) :=
  (volume.restrict (Icc a b)).smul_finite ENNReal.ofReal_ne_top

instance uniformMass_nullSingleton (a b : Point) (m : ℝ) :
    NullSingletonClass (uniformMass a b m) := by
  constructor
  intro x
  simp [uniformMass, Measure.smul_apply, smul_eq_mul]

theorem uniformMass_apply_of_subset {a b : Point} (hab : a < b) {m : ℝ} (hm : 0 ≤ m)
    {s : Set Point} (hs : MeasurableSet s) (hsub : Icc a b ⊆ s) :
    uniformMass a b m s = ENNReal.ofReal m := by
  have hlen : 0 < b.val - a.val := sub_pos.mpr hab
  rw [uniformMass, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    inter_eq_right.mpr hsub, unitInterval.volume_Icc, ← ENNReal.ofReal_mul (div_nonneg hm hlen.le),
    div_mul_cancel₀ _ hlen.ne']

end FairDivision.Cake.UniformInterval
