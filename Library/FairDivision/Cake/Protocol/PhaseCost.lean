import FairDivision.Cake.Protocol.PhaseCursor
import Mathlib.MeasureTheory.Measure.Prod

/-! # Expected costs after a bounded phase checkpoint -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Replay.PhaseCursor

open MeasureTheory Set
open scoped ENNReal

variable {n : ℕ} (phase : PhaseCursor n) {α : Type*} [MeasurableSpace α]

def postCost (observe : ℕ × RunState n → α) (cost : α × Seed → ℝ≥0∞) (seed : Seed) : ℝ≥0∞ :=
  cost (observe (phase.checkpoint seed), seedTail (phase.cursor seed) seed)

/-- Skip inactive checkpoints. Include charged failures in `active`. -/
def gateCost (active : Set α) (cost : α × Seed → ℝ≥0∞) : α × Seed → ℝ≥0∞ :=
  (active ×ˢ (univ : Set Seed)).indicator cost

/-- The recorded checkpoint and its fresh seed tail are jointly measurable. -/
theorem measurable_postInput (hHit : MeasurableSet phase.hit) (hKeep : phase.KeepsCursor)
    {observe : ℕ × RunState n → α} (hObserve : Measurable observe) :
    Measurable (fun seed =>
      (observe (phase.checkpoint seed), seedTail (phase.cursor seed) seed)) := by
  have hc : Measurable phase.cursor := measurable_to_countable' fun k => by
    obtain ⟨A, hA, he⟩ := phase.isStoppingCursor hHit hKeep k
    change MeasurableSet {seed | phase.cursor seed = k}
    rw [he]
    have hp : Measurable (seedPrefix k) := Measurable.of_eval fun i => measurable_pi_apply i.val
    exact hp hA
  have ht : Measurable (fun z : Seed × ℕ => seedTail z.2 z.1) :=
    measurable_from_prod_countable_left fun k =>
      Measurable.of_eval fun i => measurable_pi_apply (k + i)
  exact (hObserve.comp (phase.measurable_checkpoint hHit)).prodMk
    (ht.comp (measurable_id.prodMk hc))

private instance : IsProbabilityMeasure seedLaw := by
  unfold seedLaw
  infer_instance

theorem lintegral_postCost_eq (hHit : MeasurableSet phase.hit) (hKeep : phase.KeepsCursor)
    {observe : ℕ × RunState n → α} (hObserve : Measurable observe)
    {cost : α × Seed → ℝ≥0∞} (hCost : Measurable cost) :
    (∫⁻ seed, phase.postCost observe cost seed ∂seedLaw) =
      ∫⁻ seed, (∫⁻ tail, cost (observe (phase.checkpoint seed), tail) ∂seedLaw) ∂seedLaw := by
  have hObserved := hObserve.comp (phase.measurable_checkpoint hHit)
  have hInput := phase.measurable_postInput hHit hKeep hObserve
  simp only [postCost]
  rw [← lintegral_map hCost hInput, phase.freshTape_law hHit hKeep hObserve,
    lintegral_prod _ hCost.aemeasurable,
    lintegral_map (hCost.lintegral_prod_right' (ν := seedLaw)) hObserved]
  rfl

theorem expected_postCost_le (hHit : MeasurableSet phase.hit) (hKeep : phase.KeepsCursor)
    {observe : ℕ × RunState n → α} (hObserve : Measurable observe)
    {cost : α × Seed → ℝ≥0∞} (hCost : Measurable cost) (bound : α → ℝ≥0∞)
    (hBound : ∀ seed,
      (∫⁻ tail, cost (observe (phase.checkpoint seed), tail) ∂seedLaw) ≤
        bound (observe (phase.checkpoint seed))) :
    (∫⁻ seed, phase.postCost observe cost seed ∂seedLaw) ≤
      ∫⁻ seed, bound (observe (phase.checkpoint seed)) ∂seedLaw := by
  rw [phase.lintegral_postCost_eq hHit hKeep hObserve hCost]
  exact lintegral_mono hBound

theorem expected_activeCost_le_weighted
    (hHit : MeasurableSet phase.hit) (hKeep : phase.KeepsCursor)
    {observe : ℕ × RunState n → α} (hObserve : Measurable observe)
    {cost : α × Seed → ℝ≥0∞} (hCost : Measurable cost)
    {active : Set α} (hActive : MeasurableSet active) (bound : α → ℝ≥0∞)
    (hBound : ∀ seed, observe (phase.checkpoint seed) ∈ active →
      (∫⁻ tail, cost (observe (phase.checkpoint seed), tail) ∂seedLaw) ≤
        bound (observe (phase.checkpoint seed))) :
    (∫⁻ seed, phase.postCost observe (gateCost active cost) seed ∂seedLaw) ≤
      ∫⁻ seed, active.indicator bound (observe (phase.checkpoint seed)) ∂seedLaw := by
  have hGated : Measurable (gateCost active cost) :=
    hCost.indicator (hActive.prod MeasurableSet.univ)
  refine phase.expected_postCost_le hHit hKeep hObserve hGated (active.indicator bound) ?_
  intro seed
  by_cases ha : observe (phase.checkpoint seed) ∈ active
  · simpa [gateCost, ha] using hBound seed ha
  · simp [gateCost, ha]

theorem expected_activeCost_le_uniform
    (hHit : MeasurableSet phase.hit) (hKeep : phase.KeepsCursor)
    {observe : ℕ × RunState n → α} (hObserve : Measurable observe)
    {cost : α × Seed → ℝ≥0∞} (hCost : Measurable cost)
    {active : Set α} (hActive : MeasurableSet active) (K : ℝ≥0∞)
    (hBound : ∀ seed, observe (phase.checkpoint seed) ∈ active →
      (∫⁻ tail, cost (observe (phase.checkpoint seed), tail) ∂seedLaw) ≤ K) :
    (∫⁻ seed, phase.postCost observe (gateCost active cost) seed ∂seedLaw) ≤
      K * seedLaw ((observe ∘ phase.checkpoint) ⁻¹' active) ∧
    (∫⁻ seed, phase.postCost observe (gateCost active cost) seed ∂seedLaw) ≤ K := by
  have h := phase.expected_activeCost_le_weighted hHit hKeep hObserve hCost hActive (fun _ => K)
    hBound
  have hObserved := hObserve.comp (phase.measurable_checkpoint hHit)
  have hProbability :
      (∫⁻ seed, active.indicator (fun _ => K) (observe (phase.checkpoint seed)) ∂seedLaw) =
        K * seedLaw ((observe ∘ phase.checkpoint) ⁻¹' active) :=
    lintegral_indicator_const_comp hObserved hActive K
  rw [hProbability] at h
  refine ⟨h, h.trans ?_⟩
  have hμ : seedLaw ((observe ∘ phase.checkpoint) ⁻¹' active) ≤ 1 :=
    (measure_mono (subset_univ _)).trans_eq measure_univ
  calc
    K * seedLaw ((observe ∘ phase.checkpoint) ⁻¹' active) ≤ K * 1 :=
      by gcongr
    _ = K := mul_one K

end FairDivision.Cake.Replay.PhaseCursor
