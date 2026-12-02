import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Geometric tails and query charges for adaptive retries -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.RetryCost

open MeasureTheory Set
open scoped ENNReal

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]

structure Process (μ : Measure Ω) (ν : Measure U) (X : ℕ → Type*)
    [∀ k, MeasurableSpace (X k)] where
  step : (k : ℕ) → Ω → X k × U
  measurable_step : ∀ k, Measurable (step k)
  active : (k : ℕ) → Set (X k)
  measurable_active : ∀ k, MeasurableSet (active k)
  failure : (k : ℕ) → Set (X k × U)
  measurable_failure : ∀ k, MeasurableSet (failure k)
  step_law : ∀ k, μ.map (step k) = (μ.map (fun ω => (step k ω).1)).prod ν
  next : ∀ k ω, (step (k + 1) ω).1 ∈ active (k + 1) →
    (step k ω).1 ∈ active k ∧ step k ω ∈ failure k

namespace Process

variable {μ : Measure Ω} {ν : Measure U} {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)]
variable (R : Process μ ν X)

def reaches (k : ℕ) : Set Ω := {ω | (R.step k ω).1 ∈ R.active k}

def FailureBound (r : ℝ≥0∞) : Prop :=
  ∀ k x, x ∈ R.active k → ν (Prod.mk x ⁻¹' R.failure k) ≤ r

/-- Charge every reached trial, even if that trial fails; skipped trials cost zero. -/
def charge (raw : ℕ → Ω → ℝ≥0∞) (k : ℕ) : Ω → ℝ≥0∞ :=
  (R.reaches k).indicator (raw k)

private theorem measurable_reaches (k : ℕ) : MeasurableSet (R.reaches k) :=
  (measurable_fst.comp (R.measurable_step k)) (R.measurable_active k)

theorem measure_reaches_succ_le [SFinite ν] {r : ℝ≥0∞}
    (hFail : R.FailureBound r) (k : ℕ) : μ (R.reaches (k + 1)) ≤ r * μ (R.reaches k) := by
  let observe (ω : Ω) : X k := (R.step k ω).1
  let event := (R.active k ×ˢ (univ : Set U)) ∩ R.failure k
  have hm : Measurable observe := measurable_fst.comp (R.measurable_step k)
  have he : MeasurableSet event :=
    ((R.measurable_active k).prod MeasurableSet.univ).inter (R.measurable_failure k)
  have hnext : R.reaches (k + 1) ⊆ R.step k ⁻¹' event := by
    intro ω hω
    obtain ⟨ha, hf⟩ := R.next k ω hω
    exact ⟨⟨ha, mem_univ _⟩, hf⟩
  have hsection (x : X k) :
      ν (Prod.mk x ⁻¹' event) ≤ (R.active k).indicator (fun _ => r) x := by
    by_cases hx : x ∈ R.active k
    · have heq : Prod.mk x ⁻¹' event = Prod.mk x ⁻¹' R.failure k := by
        ext u
        simp [event, hx]
      rw [heq, indicator_of_mem hx]
      exact hFail k x hx
    · have heq : Prod.mk x ⁻¹' event = ∅ := by
        ext u
        simp [event, hx]
      simp [heq, hx]
  calc
    μ (R.reaches (k + 1)) ≤ μ (R.step k ⁻¹' event) := measure_mono hnext
    _ = (μ.map observe).prod ν event := by
      rw [← R.step_law k, Measure.map_apply (R.measurable_step k) he]
    _ = ∫⁻ x, ν (Prod.mk x ⁻¹' event) ∂μ.map observe := Measure.prod_apply he
    _ ≤ ∫⁻ x, (R.active k).indicator (fun _ => r) x ∂μ.map observe := lintegral_mono hsection
    _ = r * μ (R.reaches k) := by
      rw [lintegral_indicator_const (R.measurable_active k),
        Measure.map_apply hm (R.measurable_active k)]
      rfl

theorem geometric_tail [IsProbabilityMeasure μ] [SFinite ν] {r : ℝ≥0∞}
    (hFail : R.FailureBound r) (k : ℕ) : μ (R.reaches k) ≤ r ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using (prob_le_one : μ (R.reaches 0) ≤ 1)
  | succ k ih =>
    calc
      μ (R.reaches (k + 1)) ≤ r * μ (R.reaches k) := R.measure_reaches_succ_le hFail k
      _ ≤ r * r ^ k := by gcongr
      _ = r ^ (k + 1) := by rw [pow_succ']

private theorem charge_le_const {raw : ℕ → Ω → ℝ≥0∞} {k : ℕ} {ω : Ω} {q : ℝ≥0∞}
    (hCap : ω ∈ R.reaches k → raw k ω ≤ q) :
    R.charge raw k ω ≤ (R.reaches k).indicator (fun _ => q) ω := by
  by_cases h : ω ∈ R.reaches k
  · simpa [charge, h] using hCap h
  · simp [charge, h]

theorem expected_charge_tsum_le [IsProbabilityMeasure μ] [SFinite ν] {p q : ℝ≥0∞}
    (hp1 : p ≤ 1) (hFail : R.FailureBound (1 - p))
    {raw : ℕ → Ω → ℝ≥0∞} (hCap : ∀ k ω, ω ∈ R.reaches k → raw k ω ≤ q) :
    (∫⁻ ω, ∑' k, R.charge raw k ω ∂μ) ≤ q / p := by
  let envelope (k : ℕ) := (R.reaches k).indicator (fun _ => q)
  have hm (k : ℕ) : AEMeasurable (envelope k) μ :=
    (measurable_const.indicator (R.measurable_reaches k)).aemeasurable
  calc
    (∫⁻ ω, ∑' k, R.charge raw k ω ∂μ) ≤ ∫⁻ ω, ∑' k, envelope k ω ∂μ :=
      lintegral_mono fun ω => ENNReal.tsum_le_tsum fun k => R.charge_le_const (hCap k ω)
    _ = ∑' k, q * μ (R.reaches k) := by
      rw [lintegral_tsum hm]
      exact tsum_congr fun k => lintegral_indicator_const (R.measurable_reaches k) q
    _ ≤ ∑' k, q * (1 - p) ^ k :=
      ENNReal.tsum_le_tsum fun k => by gcongr; exact R.geometric_tail hFail k
    _ = q / p := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top hp1, div_eq_mul_inv]

theorem expected_charge_truncated_le [IsProbabilityMeasure μ] [SFinite ν] {p q : ℝ≥0∞}
    (hp1 : p ≤ 1) (hFail : R.FailureBound (1 - p)) (N : ℕ)
    {raw : ℕ → Ω → ℝ≥0∞} (hCap : ∀ k < N, ∀ ω, ω ∈ R.reaches k → raw k ω ≤ q) :
    (∫⁻ ω, ∑ k ∈ Finset.range N, R.charge raw k ω ∂μ) ≤ q / p := by
  refine (lintegral_mono (g := fun ω => ∑' k, R.charge (fun _ _ => q) k ω) fun ω => ?_).trans
    (R.expected_charge_tsum_le hp1 hFail (fun _ _ _ => le_rfl))
  refine (Finset.sum_le_sum fun k hk => ?_).trans (ENNReal.sum_le_tsum (Finset.range N))
  exact R.charge_le_const (hCap k (Finset.mem_range.1 hk) ω)

end Process
end FairDivision.Cake.RetryCost
