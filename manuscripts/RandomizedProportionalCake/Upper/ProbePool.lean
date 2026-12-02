import FairDivision.Cake.Probability.ProbeTail
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite pools for burnt probes

For a fixed cell, the pool excludes all agents on earlier lists and all
agents already drawn in the current batch. The finite counts do not depend
on how replay realizes a uniform draw from this pool.
-/

set_option autoImplicit false
noncomputable section

namespace RandomizedProportionalCake.Upper.ProbePool

open FairDivision.Cake

open MeasureTheory
open scoped ENNReal

variable {k : ℕ}

def meanCost (cost : Fin k → ℝ) : ℝ := (∑ i, cost i) / k

def badAgents (cost : Fin k → ℝ) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => 8 * meanCost cost < cost i

def available (listed drawn : Finset (Fin k)) : Finset (Fin k) :=
  Finset.univ \ (listed ∪ drawn)

def probeCap (δ : ℝ) (k : ℕ) : ℕ := ⌊δ * (k : ℝ) / 4⌋₊

/-- Finite Markov bound, with the all-zero cost vector handled without division by its mean. -/
theorem bad_count (cost : Fin k → ℝ) (hn : ∀ i, 0 ≤ cost i) :
    8 * (badAgents cost).card ≤ k := by
  classical
  have htotal : meanCost cost * (k : ℝ) = ∑ i, cost i := by
    by_cases hk : k = 0
    · subst k
      simp
    · exact div_mul_cancel₀ _ (by exact_mod_cast hk)
  by_cases hm : meanCost cost = 0
  · have hsum : (∑ i, cost i) = 0 := by rw [← htotal, hm, zero_mul]
    have hz := (Fintype.sum_eq_zero_iff_of_nonneg hn).1 hsum
    simp [badAgents, meanCost, hz]
  · have hmnon : 0 ≤ meanCost cost :=
      div_nonneg (Finset.sum_nonneg fun i _ => hn i) (Nat.cast_nonneg k)
    have hmpos : 0 < meanCost cost := lt_of_le_of_ne hmnon (Ne.symm hm)
    have hlow := Finset.card_nsmul_le_sum (badAgents cost) cost (8 * meanCost cost)
      (fun i hi => (Finset.mem_filter.1 hi).2.le)
    have hu : (∑ i ∈ badAgents cost, cost i) ≤ ∑ i, cost i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hn i)
    have hs : (8 * ((badAgents cost).card : ℝ)) * meanCost cost ≤ (k : ℝ) * meanCost cost := by
      calc
        _ = (badAgents cost).card • (8 * meanCost cost) := by rw [nsmul_eq_mul]; ring
        _ ≤ ∑ i, cost i := hlow.trans hu
        _ = _ := by rw [mul_comm, htotal]
    have hc : 8 * ((badAgents cost).card : ℝ) ≤ (k : ℝ) := by
      by_contra! hlt
      exact (not_lt_of_ge hs) (mul_lt_mul_of_pos_right hlt hmpos)
    exact_mod_cast hc

theorem half_pool (listed drawn : Finset (Fin k)) {cap : ℕ}
    (hcap : 4 * cap ≤ k) (hl : listed.card ≤ cap) (hd : drawn.card ≤ cap) :
    k ≤ 2 * (available listed drawn).card := by
  have hc : (available listed drawn).card = k - (listed ∪ drawn).card := by
    unfold available
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hu := Finset.card_union_le listed drawn
  omega

theorem uniform_bad_le [MeasurableSpace (Fin k)] [MeasurableSingletonClass (Fin k)]
    (cost : Fin k → ℝ) (hn : ∀ i, 0 ≤ cost i) (hk : 0 < k)
    (pool : Finset (Fin k)) (hp : k ≤ 2 * pool.card) :
    Measure.uniformOfFinset pool (↑(badAgents cost) : Set (Fin k)) ≤ (4 : ℝ≥0∞)⁻¹ := by
  classical
  rw [Measure.uniformOfFinset_apply]
  calc
    _ = ((pool ∩ badAgents cost).card : ℝ≥0∞) / (pool.card : ℝ≥0∞) := by
      apply congrArg (fun s : Finset (Fin k) => (s.card : ℝ≥0∞) / (pool.card : ℝ≥0∞))
      ext i
      simp
    _ ≤ _ := ProbeTail.pool_bad_mass_le_quarter pool (badAgents cost) k hk (bad_count cost hn) hp

/-- `spent` excludes the current batch; the budget test reserves the whole batch. -/
theorem executed_prefix [MeasurableSpace (Fin k)] [MeasurableSingletonClass (Fin k)]
    (cost : Fin k → ℝ) (hn : ∀ i, 0 ≤ cost i) (hk : 0 < k)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (listed drawn : Finset (Fin k))
    {spent h t : ℕ} (hl : listed.card ≤ spent) (hb : spent + 4*h ≤ probeCap δ k)
    (hd : drawn.card ≤ t) (ht : t < 4*h) :
    k ≤ 2 * (available listed drawn).card ∧
      Measure.uniformOfFinset (available listed drawn) (↑(badAgents cost) : Set (Fin k)) ≤
        (4 : ℝ≥0∞)⁻¹ := by
  have hcap : 4 * probeCap δ k ≤ k := by
    have hf : (probeCap δ k : ℝ) ≤ δ * (k : ℝ) / 4 :=
      Nat.floor_le (div_nonneg (mul_nonneg hδ (Nat.cast_nonneg k)) (by norm_num))
    have hδk := mul_le_mul_of_nonneg_right hδ₁ (Nat.cast_nonneg (α := ℝ) k)
    have hc : 4 * (probeCap δ k : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast hc
  have hp := half_pool listed drawn hcap (by omega) (by omega)
  exact ⟨hp, uniform_bad_le cost hn hk _ hp⟩

/-- Replay supplies the uniform-draw fiber identity; this theorem converts it
into the weaker cross-multiplied conditional law consumed by `ProbeTail`. -/
theorem quarterLaw_of_uniform_prefix {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace (Fin k)] [MeasurableSingletonClass (Fin k)] (μ : Measure Ω)
    (cost : Fin k → ℝ) (hn : ∀ i, 0 ≤ cost i) (hk : 0 < k)
    (start : Set Ω) (bad : ℕ → Set Ω) (n cap : ℕ) (hcap : 4*cap ≤ k) (hb : n ≤ cap)
    (history : ℕ → Ω → α) (listed drawn : ℕ → α → Finset (Fin k))
    (hl : ∀ i < n, ∀ a, (listed i a).card ≤ cap)
    (hd : ∀ i < n, ∀ a, (drawn i a).card ≤ i)
    (hstart : MeasurableSet start) (hhist : ∀ i a, MeasurableSet {ω | history i ω = a})
    (hprior : ∀ i < n, ∀ j < i, ∀ ω ω', history i ω = history i ω' →
      (ω ∈ bad j ↔ ω' ∈ bad j))
    (huniform : ∀ i < n, ∀ a,
      μ ((start ∩ {ω | history i ω = a}) ∩ bad i) =
        Measure.uniformOfFinset (available (listed i a) (drawn i a))
          (↑(badAgents cost) : Set (Fin k)) * μ (start ∩ {ω | history i ω = a})) :
    ProbeTail.QuarterLaw μ start bad n := by
  apply ProbeTail.quarterLaw_of_prefix_fibers μ start bad n history hstart hhist hprior
  intro i hi a
  have hp := half_pool (listed i a) (drawn i a) hcap (hl i hi a) ((hd i hi a).trans (by omega))
  rw [huniform i hi a]
  exact mul_le_mul_of_nonneg_right (uniform_bad_le cost hn hk _ hp) zero_le

end RandomizedProportionalCake.Upper.ProbePool
