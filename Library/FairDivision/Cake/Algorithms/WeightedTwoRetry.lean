import FairDivision.Cake.Protocol.FreshTape
import FairDivision.Cake.Protocol.Replay
import FairDivision.Cake.Probability.RetryCost
import FairDivision.Cake.Probability.CircleTrial

/-! # Four fresh draws per reached trial -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.WeightedTwoRetry

open MeasureTheory Set Filter
open scoped ENNReal Topology
open CircleTrial (TrialSeed trialLaw)
open Replay (seedTail seedPrefix)

private instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance
private instance : IsProbabilityMeasure trialLaw := by unfold trialLaw; infer_instance

def block (first : ℕ) (seed : Seed) : TrialSeed := fun i => seed (first + i.val)

theorem measurable_block (first : ℕ) : Measurable (block first) :=
  Measurable.of_eval fun i => measurable_pi_apply (first + i.val)

theorem map_block (first : ℕ) : seedLaw.map (block first) = trialLaw := by
  have hi : Function.Injective (fun i : Fin 4 => first + i.val) :=
    fun _ _ he => Fin.ext (Nat.add_left_cancel he)
  unfold seedLaw trialLaw block
  rw [Measure.map_infinitePi_infinitePi_of_inj hi, Measure.infinitePi_eq_pi]

variable {S : Type*}

def active : Set (Unit ⊕ S) := range Sum.inr

private theorem measurableSet_active [MeasurableSpace S] :
    MeasurableSet (active : Set (Unit ⊕ S)) := by
  rw [active, ← Set.image_univ]
  exact MeasurableSet.univ.inr_image

def step (trial : S × TrialSeed → Unit ⊕ S) (u : TrialSeed) :
    Unit ⊕ S → Unit ⊕ S
  | .inl _ => .inl ()
  | .inr s => trial (s, u)

theorem measurable_step [MeasurableSpace S] (trial : S × TrialSeed → Unit ⊕ S)
    (htrial : Measurable trial) :
    Measurable (fun z : (Unit ⊕ S) × TrialSeed => step trial z.2 z.1) := by
  have h : Measurable (fun z : TrialSeed × (Unit ⊕ S) => step trial z.1 z.2) := by
    exact Replay.measurable_prod_sum measurable_const (htrial.comp measurable_swap)
  exact h.comp measurable_swap

def replay (trial : S × TrialSeed → Unit ⊕ S) (start : S) (seed : Seed) :
    ℕ → Unit ⊕ S
  | 0 => .inr start
  | k + 1 => step trial (block (4 * k) seed) (replay trial start seed k)

theorem measurable_replay [MeasurableSpace S] (trial : S × TrialSeed → Unit ⊕ S)
    (htrial : Measurable trial) (start : S) (k : ℕ) :
    Measurable (fun seed : Seed => replay trial start seed k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (measurable_step trial htrial).comp (ih.prodMk (measurable_block (4 * k)))

theorem replay_prefix (trial : S × TrialSeed → Unit ⊕ S) (start : S)
    (seed other : Seed) (k : ℕ) (h : ∀ i < 4 * k, seed i = other i) :
    replay trial start seed k = replay trial start other k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp : ∀ i < 4 * k, seed i = other i := fun i hi => h i (by omega)
    have hb : block (4*k) seed = block (4*k) other := by
      funext i
      exact h _ (by have := i.isLt; omega)
    rw [replay, replay, ih hp, hb]

private def extend (k : ℕ) (w : Fin k → Point) : Seed :=
  fun i => if hi : i < k then w ⟨i, hi⟩ else 0

private theorem measurable_extend (k : ℕ) : Measurable (extend k) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i < k
  · simpa only [extend, dite_eq_left hi] using
      (measurable_pi_apply (X := fun _ : Fin k => Point) ⟨i, hi⟩)
  · simpa only [extend, dite_eq_right hi] using
      (measurable_const : Measurable (fun _ : Fin k → Point => (0 : Point)))

/-- The next block has its full independent trial law, jointly with all previously
recorded observations. The stopped state can remember the full query transcript. -/
theorem next_law [MeasurableSpace S] (trial : S × TrialSeed → Unit ⊕ S)
    (htrial : Measurable trial) (start : S) (k : ℕ) :
    let seen := fun seed : Seed => replay trial start seed k
    seedLaw.map (fun seed => (seen seed, block (4*k) seed)) =
      (seedLaw.map seen).prod trialLaw := by
  let seen := fun seed : Seed => replay trial start seed k
  have hC : Replay.IsStoppingCursor (fun _ => 4*k) := by
    intro j
    by_cases hj : 4*k = j
    · exact ⟨univ, MeasurableSet.univ, by simp [hj]⟩
    · exact ⟨∅, MeasurableSet.empty, by simp [hj]⟩
  have hS : Replay.IsPrefixObservation (fun _ => 4*k) seen := by
    intro j
    refine ⟨seen ∘ extend j, (measurable_replay trial htrial start k).comp (measurable_extend j), ?_⟩
    intro seed hj
    change 4*k = j at hj
    subst j
    apply replay_prefix
    intro i hi
    simp only [extend, dite_eq_left hi, seedPrefix]
  have he := Replay.stopped_seedTail_law (fun _ => 4*k) seen hC hS
  let f : (Unit ⊕ S) × Seed → (Unit ⊕ S) × TrialSeed := Prod.map id (block 0)
  have hf : Measurable f := measurable_id.prodMap (measurable_block 0)
  have hm : Measurable (fun seed => (seen seed, seedTail (4*k) seed)) :=
    (measurable_replay trial htrial start k).prodMk
      (Measurable.of_eval fun i => measurable_pi_apply (4*k + i))
  change seedLaw.map (fun seed => (seen seed, block (4*k) seed)) = (seedLaw.map seen).prod trialLaw
  rw [show (fun seed => (seen seed, block (4*k) seed)) =
      f ∘ (fun seed => (seen seed, seedTail (4*k) seed)) by
        funext seed
        simp only [f, Function.comp_apply, Prod.map_apply, id_eq, Prod.mk.injEq, true_and]
        funext i
        simp [block, seedTail],
    ← Measure.map_map hf hm, he]
  change ((seedLaw.map seen).prod seedLaw).map (Prod.map id (block 0)) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_block 0), Measure.map_id, map_block]

def reaches (trial : S × TrialSeed → Unit ⊕ S) (start : S) (k : ℕ) : Set Seed :=
  {seed | replay trial start seed k ∈ active}

private def proc [MeasurableSpace S] (trial : S × TrialSeed → Unit ⊕ S)
    (htrial : Measurable trial) (start : S) :
    RetryCost.Process seedLaw trialLaw (fun _ => Unit ⊕ S) where
  step k seed := (replay trial start seed k, block (4*k) seed)
  measurable_step k := (measurable_replay trial htrial start k).prodMk (measurable_block _)
  active _ := active
  measurable_active _ := measurableSet_active
  failure _ := (fun z => step trial z.2 z.1) ⁻¹' active
  measurable_failure _ := measurable_step trial htrial measurableSet_active
  step_law k := next_law trial htrial start k
  next k seed h := by
    change step trial (block (4*k) seed) (replay trial start seed k) ∈ active at h
    refine ⟨?_, h⟩
    rcases he : replay trial start seed k with u | s
    · have hh : Sum.inl () ∈ (active : Set (Unit ⊕ S)) := by simpa only [he, step] using h
      simp [active] at hh
    · exact ⟨s, rfl⟩

private theorem failure_bound [MeasurableSpace S] (trial : S × TrialSeed → Unit ⊕ S)
    (htrial : Measurable trial) (start : S) (p : ℝ≥0∞)
    (hp : ∀ s, trialLaw {u | trial (s, u) ∈ active} ≤ 1 - p) :
    (proc trial htrial start).FailureBound (1 - p) := by
  rintro k _ ⟨s, rfl⟩
  exact hp s

theorem reaches_le [MeasurableSpace S] (trial : S × TrialSeed → Unit ⊕ S)
    (htrial : Measurable trial) (start : S) (p : ℝ≥0∞)
    (hp : ∀ s, trialLaw {u | trial (s, u) ∈ active} ≤ 1 - p) (k : ℕ) :
    seedLaw (reaches trial start k) ≤ (1 - p)^k :=
  (proc trial htrial start).geometric_tail (failure_bound trial htrial start p hp) k

theorem expected_charge_le [MeasurableSpace S] (trial : S × TrialSeed → Unit ⊕ S)
    (htrial : Measurable trial) (start : S) (p q : ℝ≥0∞) (hp1 : p ≤ 1)
    (hp : ∀ s, trialLaw {u | trial (s, u) ∈ active} ≤ 1 - p) :
    (∫⁻ seed, ∑' k, (reaches trial start k).indicator (fun _ => q) seed ∂seedLaw) ≤ q / p :=
  (proc trial htrial start).expected_charge_tsum_le hp1
    (failure_bound trial htrial start p hp) (raw := fun _ _ => q) (fun _ _ _ => le_rfl)

theorem ae_stop [MeasurableSpace S] (trial : S × TrialSeed → Unit ⊕ S)
    (htrial : Measurable trial) (start : S) (p : ℝ≥0∞) (hp0 : 0 < p)
    (hp : ∀ s, trialLaw {u | trial (s, u) ∈ active} ≤ 1 - p) :
    ∀ᵐ seed ∂seedLaw, ∃ k, replay trial start seed k = Sum.inl () := by
  let never := {seed : Seed | ¬ ∃ k, replay trial start seed k = Sum.inl ()}
  have hn (k : ℕ) : never ⊆ reaches trial start k := by
    intro seed hseed
    change replay trial start seed k ∈ active
    rcases he : replay trial start seed k with u | s
    · cases u
      exact (hseed ⟨k, he⟩).elim
    · exact ⟨s, rfl⟩
  have lim : Tendsto (fun k : ℕ => (1-p)^k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp0.ne')
  exact ae_iff.mpr (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds lim
      (fun k => (measure_mono (hn k)).trans (reaches_le trial htrial start p hp k))) bot_le)

end FairDivision.Cake.WeightedTwoRetry
