import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace FairDivision.BF.Addendum.QueryRandomizedAveraging

open MeasureTheory
open scoped BigOperators ENNReal

/-- A deterministic cap on the number of successes bounds pointwise randomized
success on the same finite family. For capped replay, take `success input` to
be its correctness event and use the pointwise bound for that capped program. -/
theorem pointwise_success_mul_card_le {Input Seed : Type*} [MeasurableSpace Seed]
    (μ : Measure Seed) [IsProbabilityMeasure μ] (inputs : Finset Input)
    (success : Input → Set Seed) (s : ℝ≥0∞) (B : ℕ)
    (hmeasurable : ∀ input ∈ inputs, MeasurableSet (success input))
    (hpointwise : ∀ input ∈ inputs, s ≤ μ (success input))
    (hcount : ∀ seed, by
      classical
      exact (inputs.filter (fun input => seed ∈ success input)).card ≤ B) :
    s * (inputs.card : ℝ≥0∞) ≤ (B : ℝ≥0∞) := by
  classical
  let indicator (input : Input) : Seed → ℝ≥0∞ := (success input).indicator 1
  have hindicator : ∀ input ∈ inputs, Measurable (indicator input) :=
    fun input hinput => measurable_const.indicator (hmeasurable input hinput)
  have hsum (seed : Seed) :
      (∑ input ∈ inputs, indicator input seed) =
        ((inputs.filter (fun input => seed ∈ success input)).card : ℝ≥0∞) := by
    calc
      _ = ∑ input ∈ inputs.filter (fun input => seed ∈ success input), (1 : ℝ≥0∞) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun input _ => by simp [indicator, Set.indicator]
      _ = _ := by simp
  calc
    s * (inputs.card : ℝ≥0∞) = ∑ _input ∈ inputs, s := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ input ∈ inputs, μ (success input) := Finset.sum_le_sum hpointwise
    _ = ∑ input ∈ inputs, ∫⁻ seed, indicator input seed ∂μ := by
      exact Finset.sum_congr rfl fun input hinput =>
        (lintegral_indicator_one (hmeasurable input hinput)).symm
    _ = ∫⁻ seed, ∑ input ∈ inputs, indicator input seed ∂μ :=
      (lintegral_finsetSum inputs hindicator).symm
    _ ≤ ∫⁻ _, (B : ℝ≥0∞) ∂μ := lintegral_mono fun seed => by
      rw [hsum seed, ← ENNReal.coe_natCast (inputs.filter (fun input => seed ∈ success input)).card,
        ← ENNReal.coe_natCast B, ENNReal.coe_le_coe, Nat.cast_le]
      exact hcount seed
    _ = (B : ℝ≥0∞) := by simp [lintegral_const]


end FairDivision.BF.Addendum.QueryRandomizedAveraging
