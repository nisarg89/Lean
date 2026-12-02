import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded list-repair drift

The potential is natural-valued and need not be measurable. Only the events
counting strict decreases are integrated. The drift law is an unconditional
inequality on intersected events, so the proof assumes nothing about replay
or independence. The round contract supplies the fixed positive `δ`.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Repair

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- Counting only selected strict decreases spends at most the initial potential. -/
theorem count_strict_steps (remaining : ℕ → ℕ) (hit : ℕ → Prop) [DecidablePred hit]
    (T : ℕ) (hmono : ∀ t < T, remaining (t+1) ≤ remaining t)
    (hstrict : ∀ t < T, hit t → remaining (t+1) < remaining t) :
    (∑ t ∈ Finset.range T, if hit t then 1 else 0) + remaining T ≤ remaining 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hprev := ih (fun t ht => hmono t (by omega)) (fun t ht => hstrict t (by omega))
    have hlast := hmono T (Nat.lt_succ_self T)
    rw [Finset.sum_range_succ]
    by_cases hb : hit T
    · have hh := hstrict T (Nat.lt_succ_self T) hb
      simp only [ite_eq_left hb]
      omega
    · simp only [ite_eq_right hb]
      omega

section Measure

variable {Ω : Type*} [MeasurableSpace Ω]

def progress (bad : ℕ → Set Ω) (remaining : ℕ → Ω → ℕ) (t : ℕ) : Set Ω :=
  {ω | ω ∈ bad t ∧ remaining (t+1) ω < remaining t ω}

/-- The fields are the conjuncts of the comparator drift law, with `δ` explicit. -/
structure RepairStepLaw (μ : Measure Ω) (δ : ℝ) (T : ℕ)
    (bad : ℕ → Set Ω) (remaining : ℕ → Ω → ℕ) : Prop where
  bad_measurable : ∀ t < T, MeasurableSet (bad t)
  terminal_measurable : MeasurableSet (bad T)
  nested : ∀ t < T, bad (t+1) ⊆ bad t
  drift : ∀ t < T, μ (bad t) * ENNReal.ofReal (δ / 4) ≤ μ (progress bad remaining t)
  progress_measurable : ∀ t < T, MeasurableSet (progress bad remaining t)
  potential_nonincreasing : ∀ t < T, ∀ ω, remaining (t+1) ω ≤ remaining t ω

omit [MeasurableSpace Ω] in
private theorem nested_of_steps (bad : ℕ → Set Ω) (T : ℕ)
    (hstep : ∀ t < T, bad (t+1) ⊆ bad t) : ∀ s ≤ T, ∀ t ≤ s, bad s ⊆ bad t := by
  intro s
  induction s with
  | zero =>
    intro _ t ht
    have he : t = 0 := by omega
    subst t
    exact Subset.rfl
  | succ s ih =>
    intro hs t ht
    by_cases h : t = s + 1
    · subst t
      exact Subset.rfl
    · exact (hstep s (by omega)).trans (ih (by omega) t (by omega))

/-- Sum the probabilities of the counted progress events, without assuming
measurability of `remaining` or any independence. -/
theorem sum_progress_measure_le (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : ℝ)
    (T k : ℕ) (bad : ℕ → Set Ω) (remaining : ℕ → Ω → ℕ)
    (law : RepairStepLaw μ δ T bad remaining) (hcount : ∀ ω, remaining 0 ω ≤ k) :
    (∑ t ∈ Finset.range T, μ (progress bad remaining t)) ≤ (k : ℝ≥0∞) := by
  classical
  let I (t : ℕ) : Ω → ℝ≥0∞ := (progress bad remaining t).indicator 1
  have hpoint (ω : Ω) : (∑ t ∈ Finset.range T, I t ω) ≤ (k : ℝ≥0∞) := by
    let hit := fun t => ω ∈ progress bad remaining t
    have hc := count_strict_steps (fun t => remaining t ω) hit T
      (fun t ht => law.potential_nonincreasing t ht ω) (fun _ _ hh => hh.2)
    have hcn : (∑ t ∈ Finset.range T, if hit t then (1 : ℕ) else 0) ≤ k := by
      have h₀ := hcount ω
      omega
    calc
      _ = ((∑ t ∈ Finset.range T, if hit t then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : hit t <;> simp [I, hit, ht]
      _ ≤ _ := by exact_mod_cast hcn
  calc
    _ = ∫⁻ ω, ∑ t ∈ Finset.range T, I t ω ∂μ := by
      have hI (t : ℕ) (ht : t ∈ Finset.range T) : Measurable (I t) :=
        measurable_const.indicator (law.progress_measurable t (Finset.mem_range.mp ht))
      rw [lintegral_finsetSum _ hI]
      apply Finset.sum_congr rfl
      intro t ht
      exact (lintegral_indicator_one (law.progress_measurable t (Finset.mem_range.mp ht))).symm
    _ ≤ ∫⁻ _ : Ω, (k : ℝ≥0∞) ∂μ := lintegral_mono hpoint
    _ = _ := by simp

theorem terminal_drift_budget (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : ℝ)
    (T k : ℕ) (bad : ℕ → Set Ω) (remaining : ℕ → Ω → ℕ)
    (law : RepairStepLaw μ δ T bad remaining) (hcount : ∀ ω, remaining 0 ω ≤ k) :
    (T : ℝ≥0∞) * (μ (bad T) * ENNReal.ofReal (δ / 4)) ≤ (k : ℝ≥0∞) := by
  calc
    _ = ∑ _t ∈ Finset.range T, μ (bad T) * ENNReal.ofReal (δ / 4) := by
      simp [nsmul_eq_mul]
    _ ≤ ∑ t ∈ Finset.range T, μ (progress bad remaining t) := by
      apply Finset.sum_le_sum
      intro t ht
      have ht' := Finset.mem_range.mp ht
      have hsub := nested_of_steps bad T law.nested T le_rfl t ht'.le
      exact (mul_le_mul_of_nonneg_right (measure_mono hsub) zero_le).trans (law.drift t ht')
    _ ≤ _ := sum_progress_measure_le μ δ T k bad remaining law hcount

/-- After `⌈400k/δ⌉₊` attempts the probability of still being bad is at most `1/100`. -/
theorem repair_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : ℝ) (hδ : 0 < δ)
    (k : ℕ) (hk : 0 < k) (bad : ℕ → Set Ω) (remaining : ℕ → Ω → ℕ)
    (law : RepairStepLaw μ δ ⌈400 * (k : ℝ) / δ⌉₊ bad remaining)
    (hcount : ∀ ω, remaining 0 ω ≤ k) : μ (bad ⌈400 * (k : ℝ) / δ⌉₊) ≤ 1/100 := by
  let T := ⌈400 * (k : ℝ) / δ⌉₊
  change μ (bad T) ≤ _
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hδ₄ : 0 ≤ δ / 4 := by positivity
  have hbudget := terminal_drift_budget μ δ T k bad remaining law hcount
  have hbudgetR : (T : ℝ) * (μ.real (bad T) * (δ / 4)) ≤ (k : ℝ) := by
    have h := ENNReal.toReal_mono (show (k : ℝ≥0∞) ≠ ∞ by simp) hbudget
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ₄] using h
  have hsteps : 100 * (k : ℝ) ≤ (T : ℝ) * (δ / 4) := by
    calc
      _ = (400 * (k : ℝ) / δ) * (δ / 4) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hδ₄
  have hmul : 100 * (k : ℝ) * μ.real (bad T) ≤ (k : ℝ) := by
    calc
      _ ≤ ((T : ℝ) * (δ / 4)) * μ.real (bad T) :=
        mul_le_mul_of_nonneg_right hsteps ENNReal.toReal_nonneg
      _ = (T : ℝ) * (μ.real (bad T) * (δ / 4)) := by ring
      _ ≤ _ := hbudgetR
  have hreal : μ.real (bad T) ≤ 1/100 := by
    by_contra! h
    have hc := mul_lt_mul_of_pos_left h (show 0 < 100 * (k : ℝ) by positivity)
    have he : 100 * (k : ℝ) * (1/100) = (k : ℝ) := by ring
    rw [he] at hc
    exact hmul.not_gt hc
  calc
    μ (bad T) = ENNReal.ofReal (μ.real (bad T)) :=
      (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ ENNReal.ofReal (1/100) := ENNReal.ofReal_le_ofReal hreal
    _ = 1/100 := by norm_num [ENNReal.ofReal_div_of_pos]

end Measure

end FairDivision.Cake.Repair
