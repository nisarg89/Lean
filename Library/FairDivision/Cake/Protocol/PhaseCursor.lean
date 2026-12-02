import FairDivision.Cake.Protocol.Replay
import FairDivision.Cake.Protocol.FreshTape

/-! # Bounded phase checkpoints and fresh post-phase seeds -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Replay

open MeasureTheory Set

structure PhaseCursor (n : ℕ) where
  protocol : Protocol n
  profile : Profile n
  policy : CutPolicy n
  initial : RunState n
  cutoff : ℕ
  hit : Set (RunState n)

namespace PhaseCursor

variable {n : ℕ} (phase : PhaseCursor n)

def stage (seed : Seed) (t : ℕ) : RunState n :=
  phase.protocol.runFrom phase.profile phase.policy seed phase.initial t

/-- A public timeout is always a candidate; earlier candidates are actual hits. -/
private def selects (seed : Seed) (t : ℕ) : Prop :=
  t = phase.cutoff ∨ phase.stage seed t ∈ phase.hit

private theorem exists_selects (seed : Seed) : ∃ t, phase.selects seed t :=
  ⟨phase.cutoff, Or.inl rfl⟩

def checkpointTime (seed : Seed) : ℕ := by
  classical
  exact Nat.find (phase.exists_selects seed)

def checkpoint (seed : Seed) : ℕ × RunState n :=
  (phase.checkpointTime seed, phase.stage seed (phase.checkpointTime seed))

private def drawCursor : RunState n → ℕ
  | .running _ _ d => d
  | .returned _ _ _ => 0

def cursor (seed : Seed) : ℕ := drawCursor (phase.checkpoint seed).2

/-- Only the selected checkpoint must still carry a draw cursor. -/
def KeepsCursor : Prop :=
  ∀ seed, ∃ h tr d, (phase.checkpoint seed).2 = .running h tr d

theorem checkpointTime_spec (seed : Seed) :
    phase.checkpointTime seed ≤ phase.cutoff ∧
      (phase.checkpointTime seed = phase.cutoff ∨ (phase.checkpoint seed).2 ∈ phase.hit) ∧
      ∀ u < phase.checkpointTime seed, phase.stage seed u ∉ phase.hit := by
  classical
  refine ⟨Nat.find_min' (phase.exists_selects seed) (Or.inl rfl),
    Nat.find_spec (phase.exists_selects seed), fun u hu h => ?_⟩
  exact Nat.find_min (phase.exists_selects seed) hu (Or.inr h)

private theorem measurable_stage (t : ℕ) : Measurable (fun seed => phase.stage seed t) :=
  (measurable_runFrom phase.protocol phase.profile phase.policy t).comp
    (measurable_id.prodMk measurable_const)

private theorem measurable_checkpointTime (hHit : MeasurableSet phase.hit) :
    Measurable phase.checkpointTime := by
  classical
  refine measurable_find phase.exists_selects fun t => ?_
  by_cases ht : t = phase.cutoff
  · simp [selects, ht]
  · simp only [selects, ht, false_or]
    change MeasurableSet ((fun seed => phase.stage seed t) ⁻¹' phase.hit)
    exact phase.measurable_stage t hHit

theorem measurable_checkpoint (hHit : MeasurableSet phase.hit) : Measurable phase.checkpoint := by
  have ht := phase.measurable_checkpointTime hHit
  have hs := measurable_from_prod_countable_left
    (f := fun z : Seed × ℕ => phase.stage z.1 z.2) phase.measurable_stage
  exact ht.prodMk (hs.comp (measurable_id.prodMk ht))

private theorem stage_succ (seed : Seed) (t : ℕ) :
    phase.stage seed (t + 1) =
      phase.protocol.advance phase.profile phase.policy seed (phase.stage seed t) := rfl

private theorem advance_agrees {u : RunState n} {seed seed' : Seed} {h : History n}
    {tr : QueryHistory n} {d : ℕ}
    (hr : phase.protocol.advance phase.profile phase.policy seed u = .running h tr d)
    (hp : seedPrefix d seed = seedPrefix d seed') :
    ∃ h₀ tr₀ d₀, u = .running h₀ tr₀ d₀ ∧ d₀ ≤ d ∧
      phase.protocol.advance phase.profile phase.policy seed' u =
        phase.protocol.advance phase.profile phase.policy seed u := by
  cases u with
  | returned => simp [Protocol.advance] at hr
  | running h₀ tr₀ d₀ =>
    cases hs : phase.protocol.next h₀ with
    | inl req =>
      cases req <;> simp only [Protocol.advance, hs] at hr <;>
        injection hr with hh htr hd <;>
        exact ⟨h₀, tr₀, d₀, rfl, hd.le, by simp [Protocol.advance, hs]⟩
    | inr action =>
      cases action with
      | inr D => simp [Protocol.advance, hs] at hr
      | inl u =>
        cases u
        simp only [Protocol.advance, hs] at hr
        injection hr with hh htr hd
        have hp' : seedPrefix (d₀ + 1) seed = seedPrefix (d₀ + 1) seed' := by
          rw [show d₀ + 1 = d from hd]
          exact hp
        have he : seed d₀ = seed' d₀ := congrFun hp' ⟨d₀, Nat.lt_succ_self d₀⟩
        exact ⟨h₀, tr₀, d₀, rfl, (Nat.le_succ d₀).trans hd.le, by simp [Protocol.advance, hs, he]⟩

private theorem trace_agrees {seed seed' : Seed} {t d : ℕ} {h : History n} {tr : QueryHistory n}
    (hr : phase.stage seed t = .running h tr d) (hp : seedPrefix d seed = seedPrefix d seed') :
    ∀ u ≤ t, phase.stage seed' u = phase.stage seed u := by
  induction t generalizing d h tr with
  | zero =>
    intro u hu
    obtain rfl : u = 0 := Nat.eq_zero_of_le_zero hu
    rfl
  | succ t ih =>
    rw [phase.stage_succ] at hr
    obtain ⟨h₀, tr₀, d₀, hprev, hd, hadv⟩ := phase.advance_agrees hr hp
    have hp₀ : seedPrefix d₀ seed = seedPrefix d₀ seed' :=
      funext fun i => congrFun hp ⟨i.val, i.isLt.trans_le hd⟩
    have htrace := ih hprev hp₀
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hlt
    · rw [phase.stage_succ, phase.stage_succ, htrace t le_rfl, hadv]
    · exact htrace u (Nat.lt_succ_iff.mp hlt)

theorem checkpoint_eq_of_prefix (hKeep : phase.KeepsCursor) {seed seed' : Seed}
    (hPrefix : seedPrefix (phase.cursor seed) seed = seedPrefix (phase.cursor seed) seed') :
    phase.checkpoint seed' = phase.checkpoint seed := by
  classical
  obtain ⟨h, tr, d, hr⟩ := hKeep seed
  have hc : phase.cursor seed = d := by simp [cursor, hr, drawCursor]
  rw [hc] at hPrefix
  have htrace := phase.trace_agrees hr hPrefix
  have hselect (u : ℕ) (hu : u ≤ phase.checkpointTime seed) :
      phase.selects seed' u ↔ phase.selects seed u := by
    simp only [selects, htrace u hu]
  have hs := Nat.find_spec (phase.exists_selects seed)
  have ht : phase.checkpointTime seed' = phase.checkpointTime seed := by
    apply le_antisymm
    · exact Nat.find_min' (phase.exists_selects seed') ((hselect _ le_rfl).2 hs)
    · apply le_of_not_gt
      intro hlt
      exact Nat.find_min (phase.exists_selects seed) hlt
        ((hselect _ hlt.le).1 (Nat.find_spec (phase.exists_selects seed')))
  simp only [checkpoint, ht, htrace _ le_rfl]

set_option synthInstance.maxSize 1024 in
private theorem measurable_drawCursor : Measurable (@drawCursor n) := by
  let f : StateCode n → ℕ := Sum.elim (fun u => u.2.2) (fun _ => 0)
  have hf : Measurable f := (measurable_snd.comp measurable_snd).sumElim measurable_const
  have hcode : Measurable (@stateCode n) := comap_measurable _
  have heq : @drawCursor n = f ∘ stateCode := by
    funext u
    cases u <;> rfl
  rw [heq]
  exact hf.comp hcode

private theorem measurable_cursor (hHit : MeasurableSet phase.hit) : Measurable phase.cursor :=
  measurable_drawCursor.comp (measurable_snd.comp (phase.measurable_checkpoint hHit))

/-- Complete a finite prefix with zeros so checkpoint recognition can run on it. -/
private def padSeed {k : ℕ} (points : Fin k → Point) : Seed :=
  fun i => if h : i < k then points ⟨i, h⟩ else 0

private theorem seedPrefix_pad {k : ℕ} (p : Fin k → Point) : seedPrefix k (padSeed p) = p :=
  funext fun i => by simp [seedPrefix, padSeed, i.isLt]

private theorem measurable_padSeed (k : ℕ) : Measurable (@padSeed k) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i < k
  · simpa only [padSeed, dite_eq_left hi] using
      (measurable_pi_apply (⟨i, hi⟩ : Fin k) : Measurable (fun p : Fin k → Point => p ⟨i, hi⟩))
  · simpa only [padSeed, dite_eq_right hi] using
      (measurable_const : Measurable (fun _ : Fin k → Point => (0 : Point)))

theorem isStoppingCursor (hHit : MeasurableSet phase.hit) (hKeep : phase.KeepsCursor) :
    IsStoppingCursor phase.cursor := by
  intro k
  refine ⟨(phase.cursor ∘ padSeed) ⁻¹' {k},
    ((phase.measurable_cursor hHit).comp (measurable_padSeed k)) (measurableSet_singleton _), ?_⟩
  ext seed
  let padded := padSeed (seedPrefix k seed)
  change phase.cursor seed = k ↔ phase.cursor padded = k
  constructor
  · intro hc
    have he := phase.checkpoint_eq_of_prefix hKeep (seed := seed) (seed' := padded)
      (by rw [hc, seedPrefix_pad])
    simpa only [cursor, he] using hc
  · intro hc
    have he := phase.checkpoint_eq_of_prefix hKeep (seed := padded) (seed' := seed)
      (by rw [hc, seedPrefix_pad])
    simpa only [cursor, he] using hc

theorem isPrefixObservation (hHit : MeasurableSet phase.hit) (hKeep : phase.KeepsCursor)
    {α : Type*} [MeasurableSpace α] {observe : ℕ × RunState n → α}
    (hObserve : Measurable observe) :
    IsPrefixObservation phase.cursor (observe ∘ phase.checkpoint) := by
  intro k
  refine ⟨observe ∘ phase.checkpoint ∘ padSeed,
    hObserve.comp ((phase.measurable_checkpoint hHit).comp (measurable_padSeed k)), ?_⟩
  intro seed hc
  have he := phase.checkpoint_eq_of_prefix hKeep (seed := seed)
    (seed' := padSeed (seedPrefix k seed)) (by rw [hc, seedPrefix_pad])
  exact congrArg observe he.symm

theorem freshTape_law (hHit : MeasurableSet phase.hit) (hKeep : phase.KeepsCursor)
    {α : Type*} [MeasurableSpace α] {observe : ℕ × RunState n → α}
    (hObserve : Measurable observe) :
    seedLaw.map (fun seed => (observe (phase.checkpoint seed), seedTail (phase.cursor seed) seed)) =
      (seedLaw.map (observe ∘ phase.checkpoint)).prod seedLaw :=
  stopped_seedTail_law _ _ (phase.isStoppingCursor hHit hKeep)
    (phase.isPrefixObservation hHit hKeep hObserve)

end PhaseCursor
end FairDivision.Cake.Replay
