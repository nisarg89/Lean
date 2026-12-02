import FairDivision.Cake.Model
import Mathlib.Probability.Independence.InfinitePi

/-! # Fresh tails of the iid Robertson–Webb seed tape -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Replay

open MeasureTheory ProbabilityTheory Set

def seedPrefix (k : ℕ) (seed : Seed) : Fin k → Point := fun i => seed i.val

def seedTail (k : ℕ) (seed : Seed) : Seed := fun i => seed (k + i)

private instance : IsProbabilityMeasure seedLaw := by
  unfold seedLaw
  infer_instance

private theorem measurable_seedPrefix (k : ℕ) : Measurable (seedPrefix k) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

private theorem measurable_seedTail (k : ℕ) : Measurable (seedTail k) :=
  Measurable.of_eval fun i => measurable_pi_apply (k + i)

private theorem seedTail_map (k : ℕ) : seedLaw.map (seedTail k) = seedLaw := by
  exact Measure.map_infinitePi_infinitePi_of_inj
    (f := fun i : ℕ => k + i) (fun _ _ h => Nat.add_left_cancel h)

private theorem indep_prefix_tail (k : ℕ) : IndepFun (seedPrefix k) (seedTail k) seedLaw := by
  have hi : iIndepFun (fun (i : ℕ) (seed : Seed) => seed i) seedLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure Point))
      (X := fun _ x => x) (fun _ => measurable_id)
  have hd : Disjoint (Iio k) (Ici k) :=
    disjoint_left.2 fun i hi hj => (Nat.not_lt_of_ge (show k ≤ i from hj)) hi
  have hp := hi.indepFun_set (Iio k) (Ici k) hd (fun i => measurable_pi_apply i)
  let f (u : Iio k → Point) (i : Fin k) : Point := u ⟨i.val, i.isLt⟩
  let g (u : Ici k → Point) (i : ℕ) : Point := u ⟨k + i, Nat.le_add_right k i⟩
  exact hp.comp (φ := f) (ψ := g)
    (Measurable.of_eval fun i => measurable_pi_apply (⟨i.val, i.isLt⟩ : Iio k))
    (Measurable.of_eval fun i => measurable_pi_apply (⟨k + i, Nat.le_add_right k i⟩ : Ici k))

private theorem measure_prefix_inter_tail {k : ℕ} {A : Set (Fin k → Point)} {B : Set Seed}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    seedLaw (seedPrefix k ⁻¹' A ∩ seedTail k ⁻¹' B) =
      seedLaw (seedPrefix k ⁻¹' A) * seedLaw B := by
  rw [(indep_prefix_tail k).measure_inter_preimage_eq_mul A B hA hB,
    ← Measure.map_apply (measurable_seedTail k) hB, seedTail_map]

/-- Freshness holds even on a null prefix event, as a subprobability identity. -/
theorem seedTail_restrict_prefix {k : ℕ} {A : Set (Fin k → Point)} (hA : MeasurableSet A) :
    (seedLaw.restrict (seedPrefix k ⁻¹' A)).map (seedTail k) =
      seedLaw (seedPrefix k ⁻¹' A) • seedLaw := by
  ext B hB
  rw [Measure.map_apply (measurable_seedTail k) hB,
    Measure.restrict_apply (measurable_seedTail k hB), inter_comm,
    measure_prefix_inter_tail hA hB, Measure.smul_apply, smul_eq_mul]

/-- Each cursor fiber is recognizable from the draws already consumed. -/
def IsStoppingCursor (cursor : Seed → ℕ) : Prop :=
  ∀ k : ℕ, ∃ A : Set (Fin k → Point), MeasurableSet A ∧
    {seed | cursor seed = k} = seedPrefix k ⁻¹' A

/-- On each fiber a frozen observation factors measurably through the same prefix. -/
def IsPrefixObservation {α : Type*} [MeasurableSpace α]
    (cursor : Seed → ℕ) (seen : Seed → α) : Prop :=
  ∀ k : ℕ, ∃ observe : (Fin k → Point) → α, Measurable observe ∧
    ∀ seed : Seed, cursor seed = k → seen seed = observe (seedPrefix k seed)

/-- No uniform upper bound on the stopping cursor is required. -/
theorem stopped_seedTail_law {α : Type*} [MeasurableSpace α]
    (cursor : Seed → ℕ) (seen : Seed → α)
    (hcursor : IsStoppingCursor cursor) (hseen : IsPrefixObservation cursor seen) :
    seedLaw.map (fun seed => (seen seed, seedTail (cursor seed) seed)) =
      (seedLaw.map seen).prod seedLaw := by
  choose A hA hAeq using hcursor
  choose observe hobs hobsEq using hseen
  have hc : Measurable cursor := measurable_to_countable' fun k => by
    change MeasurableSet {seed | cursor seed = k}
    rw [hAeq k]
    exact measurable_seedPrefix k (hA k)
  have hTail : Measurable (fun seed => seedTail (cursor seed) seed) :=
    (measurable_from_prod_countable_left (f := fun z : Seed × ℕ => seedTail z.2 z.1)
      measurable_seedTail).comp (measurable_id.prodMk hc)
  let fiber (s : Set α) (k : ℕ) : Set Seed := seedPrefix k ⁻¹' (A k ∩ observe k ⁻¹' s)
  have hfiber (s : Set α) (k : ℕ) (u : Seed) :
      u ∈ fiber s k ↔ cursor u = k ∧ seen u ∈ s := by
    have hk : cursor u = k ↔ seedPrefix k u ∈ A k := Set.ext_iff.mp (hAeq k) u
    change (seedPrefix k u ∈ A k ∧ observe k (seedPrefix k u) ∈ s) ↔ _
    rw [← hk]
    exact and_congr_right fun hu => by rw [hobsEq k u hu]
  have hfiber_meas (s : Set α) (hs : MeasurableSet s) (k : ℕ) : MeasurableSet (fiber s k) :=
    measurable_seedPrefix k ((hA k).inter (hobs k hs))
  have hpre (s : Set α) : seen ⁻¹' s = ⋃ k, fiber s k := by
    ext u
    simp only [mem_preimage, mem_iUnion, hfiber]
    exact ⟨fun hu => ⟨cursor u, rfl, hu⟩, fun ⟨_, _, hu⟩ => hu⟩
  have hSeen : Measurable seen := fun s hs => hpre s ▸ MeasurableSet.iUnion (hfiber_meas s hs)
  refine (Measure.prod_eq ?_).symm
  intro s B hs hB
  rw [Measure.map_apply (hSeen.prodMk hTail) (hs.prod hB), Measure.map_apply hSeen hs]
  let part (k : ℕ) : Set Seed := fiber s k ∩ seedTail k ⁻¹' B
  have hpart : (fun seed => (seen seed, seedTail (cursor seed) seed)) ⁻¹' (s ×ˢ B) =
      ⋃ k, part k := by
    ext u
    simp only [part, mem_preimage, mem_prod, mem_iUnion, mem_inter_iff, hfiber]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨cursor u, ⟨rfl, h₁⟩, h₂⟩,
      fun ⟨k, ⟨hk, h₁⟩, h₂⟩ => ⟨h₁, hk.symm ▸ h₂⟩⟩
  have hd : Pairwise (fun i j => Disjoint (fiber s i) (fiber s j)) := by
    intro i j hij
    exact disjoint_left.2 fun u hi hj =>
      hij (((hfiber s i u).1 hi).1.symm.trans ((hfiber s j u).1 hj).1)
  have hdpart : Pairwise (fun i j => Disjoint (part i) (part j)) :=
    fun i j hij => (hd hij).mono inter_subset_left inter_subset_left
  rw [hpart, hpre s, measure_iUnion hdpart
    (fun k => (hfiber_meas s hs k).inter (measurable_seedTail k hB)),
    measure_iUnion hd (hfiber_meas s hs), ← ENNReal.tsum_mul_right]
  exact tsum_congr fun k => measure_prefix_inter_tail ((hA k).inter (hobs k hs)) hB

private theorem run_succ {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (t : ℕ) :
    p.run profile policy seed (t + 1) =
      p.advance profile policy seed (p.run profile policy seed t) := rfl

/-- A running state is determined by the draws it has consumed. -/
theorem run_running_prefix {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) {t d : ℕ} {h : History n} {transcript : QueryHistory n}
    {seed seed' : Seed} (ht : p.run profile policy seed t = .running h transcript d)
    (hprefix : seedPrefix d seed = seedPrefix d seed') :
    p.run profile policy seed' t = .running h transcript d := by
  induction t generalizing d h transcript with
  | zero => exact ht
  | succ t ih =>
    rw [run_succ] at ht ⊢
    cases hprev : p.run profile policy seed t with
    | returned => rw [hprev, Protocol.advance] at ht; cases ht
    | running h₀ tr₀ d₀ =>
      rw [hprev, Protocol.advance] at ht
      cases hstep : p.next h₀ with
      | inl q =>
        cases q <;> rw [hstep] at ht <;> cases ht <;>
          rw [ih hprev hprefix, Protocol.advance, hstep]
      | inr action =>
        cases action with
        | inr D => rw [hstep] at ht; cases ht
        | inl u =>
          cases u
          rw [hstep] at ht
          cases ht
          have hshort : seedPrefix d₀ seed = seedPrefix d₀ seed' :=
            funext fun i => congrFun hprefix ⟨i.val, i.isLt.trans (Nat.lt_succ_self _)⟩
          have hd : seed d₀ = seed' d₀ := congrFun hprefix ⟨d₀, Nat.lt_succ_self _⟩
          rw [ih hprev hshort, Protocol.advance, hstep, hd]

/-- A returned state has no tape cursor to offset. -/
def offsetCursor {n : ℕ} (k : ℕ) : RunState n → RunState n
  | .running h transcript d => .running h transcript (k + d)
  | .returned h D q => .returned h D q

theorem runFrom_seedTail {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (initial : RunState n) (k t : ℕ) :
    p.runFrom profile policy seed (offsetCursor k initial) t =
      offsetCursor k (p.runFrom profile policy (seedTail k seed) initial t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Protocol.runFrom, ih]
    cases p.runFrom profile policy (seedTail k seed) initial t with
    | returned => rfl
    | running h transcript d =>
      cases hs : p.next h with
      | inl q => cases q <;> simp [offsetCursor, Protocol.advance, hs]
      | inr a =>
        cases a <;> simp [offsetCursor, Protocol.advance, hs, seedTail, Nat.add_assoc]

end FairDivision.Cake.Replay
