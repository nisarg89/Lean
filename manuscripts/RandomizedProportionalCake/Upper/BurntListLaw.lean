import FairDivision.Cake.Protocol.PrefixLaws
import RandomizedProportionalCake.Upper.BurntListStage
import FairDivision.Cake.Protocol.FreshTape
import RandomizedProportionalCake.Upper.TrialTest
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.ConditionalProbability

/-!
# Laws of the burnt list probe stage

Tape allocation is unchanged: a probe batch starts at cumulative actual
spend, and blocked batches draw no ranks. `FreshTape.seedTail_restrict_prefix`
applies after a measurable event in the consumed prefix. The stage's actual
reach event is the conjunction of earlier measured rejections, so its
prefix length is exactly the current spend. `ProbeBatchReplay` supplies the
finite-block measured rejection bound; `ProbeMoments` integrates the tail.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
noncomputable section

namespace RandomizedProportionalCake.Upper.BurntListLaw

open FairDivision.Cake

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
open BurntListStage FairDivision.Cake.PrefixLaws
open FairDivision.Cake.Replay (seedPrefix seedTail seedTail_restrict_prefix)

private instance : IsProbabilityMeasure seedLaw := by
  unfold seedLaw
  infer_instance

theorem restrict_slice_law {d : ℕ} {E : Set Seed} (hE : PrefixEvent d E) (h : ℕ) :
    (seedLaw.restrict E).map (fun seed => slice seed d h) =
      seedLaw E • ProbeBatchReplay.law h := by
  obtain ⟨A, hA, rfl⟩ := hE
  have ht : Measurable (seedTail d) := measurable_pi_iff.mpr fun i => measurable_pi_apply (d+i)
  have he : (fun seed => slice seed d h) = (fun seed => slice seed 0 h) ∘ seedTail d := by
    funext seed j
    simp [slice, seedTail]
  rw [he, ← Measure.map_map (measurable_slice 0 h) ht, seedTail_restrict_prefix hA,
    Measure.map_smul _ (measurable_slice 0 h).aemeasurable, slice_map_seedLaw]

theorem cond_slice_law {d : ℕ} {E : Set Seed} (hE : PrefixEvent d E) (hpos : seedLaw E ≠ 0)
    (h : ℕ) : (ProbabilityTheory.cond seedLaw E).map (fun seed => slice seed d h) =
      ProbeBatchReplay.law h := by
  rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_slice _ _).aemeasurable, restrict_slice_law hE,
    smul_smul, ENNReal.inv_mul_cancel hpos (measure_ne_top seedLaw E), one_smul]

variable {k : ℕ} {cfg : Config k}

private theorem spent_mono (x : Input cfg) : Monotone x.spentAt :=
  monotone_nat_of_le_succ fun i => by rw [x.spentAt_succ]; exact Nat.le_add_right _ _

def rejectedAt (x : Input cfg) (i : ℕ) : Set Seed :=
  {seed | ∃ hg : x.spentAt (i+1) ≤ cfg.cap,
    ({x with seed := seed} : Input cfg).decision i hg = false}

theorem rejectedAt_prefix (x : Input cfg) (i : ℕ) : PrefixEvent (x.spentAt (i+1)) (rejectedAt x i) := by
  by_cases hg : x.spentAt (i+1) ≤ cfg.cap
  · let f (w : Fin (x.spentAt (i+1)) → Point) (j : Fin (4*2^i)) : Point :=
      w ⟨x.spentAt i + j.val, by rw [x.spentAt_succ]; exact Nat.add_lt_add_left j.isLt _⟩
    let B := ProbeBatchReplay.rejected (x.context i hg) x.cost cfg.a cfg.γ
    have hm : Measurable f := measurable_pi_iff.mpr fun j => measurable_pi_apply _
    refine ⟨f ⁻¹' B, hm (ProbeBatchReplay.measurable_rejected _ _ _ _), ?_⟩
    ext seed
    change (∃ proof : x.spentAt (i+1) ≤ cfg.cap, _ = false) ↔
      (ProbeBatchReplay.run (x.context i hg) x.cost (slice seed (x.spentAt i) (2^i))).decision
        cfg.a cfg.γ (by positivity) = false
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hg, h⟩⟩
  · exact ⟨∅, MeasurableSet.empty, by ext seed; simp [rejectedAt, hg]⟩

def reaches (x : Input cfg) (i : ℕ) : Set Seed := ⋂ j : Fin i, rejectedAt x j.val

theorem reaches_prefix (x : Input cfg) (i : ℕ) : PrefixEvent (x.spentAt i) (reaches x i) := by
  classical
  have hp (j : Fin i) : PrefixEvent (x.spentAt i) (rejectedAt x j.val) :=
    (rejectedAt_prefix x j.val).mono (spent_mono x j.isLt)
  choose A hA he using hp
  refine ⟨⋂ j : Fin i, A j, MeasurableSet.iInter hA, ?_⟩
  ext seed
  simp [reaches, he]

/-- Rejection mass on a measurable incoming event and the actual reach event.
The bound is cross-multiplied and thus also covers null events. -/
theorem reached_rejection_mass (x : Input cfg) (i : ℕ) {E : Set Seed}
    (hE : PrefixEvent x.cursor.spent E) (ha : 0 < cfg.a) (hγ : 0 < cfg.γ)
    (hb : ProbeMoments.baseSize cfg.γ cfg.a (ProbePool.meanCost x.cost) ≤ 2^i) :
    seedLaw ((E ∩ reaches x i) ∩ rejectedAt x i) ≤
      seedLaw (E ∩ reaches x i) * (4 : ℝ≥0∞)⁻¹ ^ (2^i) := by
  by_cases hg : x.spentAt (i+1) ≤ cfg.cap
  · let F := E ∩ reaches x i
    let B := ProbeBatchReplay.rejected (x.context i hg) x.cost cfg.a cfg.γ
    have hF : PrefixEvent (x.spentAt i) F :=
      (hE.mono (Nat.le_add_right _ _)).inter (reaches_prefix x i)
    have hr : rejectedAt x i = (fun seed => slice seed (x.spentAt i) (2^i)) ⁻¹' B := by
      ext seed
      change (∃ proof : x.spentAt (i+1) ≤ cfg.cap, _ = false) ↔
        (ProbeBatchReplay.run (x.context i hg) x.cost (slice seed (x.spentAt i) (2^i))).decision
          cfg.a cfg.γ (by positivity) = false
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hg, h⟩⟩
    have hm := ProbeBatchReplay.measurable_rejected (x.context i hg) x.cost cfg.a cfg.γ
    change seedLaw (F ∩ rejectedAt x i) ≤ seedLaw F * _
    rw [hr, inter_comm F, ← Measure.restrict_apply' hF.measurable,
      ← Measure.map_apply (measurable_slice _ _) hm,
      restrict_slice_law hF, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ProbeBatchReplay.rw_rejection_le _ x.profile ha hγ hb) zero_le
  · have he : rejectedAt x i = ∅ := by ext seed; simp [rejectedAt, hg]
    simp [he]


/-- The arithmetic mean of the evaluation masses of a fixed cell. -/
def cellMean {k : ℕ} (profile : Profile k) (cell : Cell) : ℝ :=
  ProbePool.meanCost (fun i => (profile i).eval cell.left cell.right)

/-- The trace includes the charged batch that could not be executed. -/
def traceAt {k : ℕ} (cfg : Config k) (profile : Profile k) (cells : List Cell)
    (j : Fin cells.length) (seed : Seed) : ProbeSchedule.Trace cfg.cap :=
  let result := run cfg profile seed cells
  result.traces.get (j.cast result.trace_count.symm)

def chargeAt {k : ℕ} (cfg : Config k) (profile : Profile k) (cells : List Cell)
    (j : Fin cells.length) (seed : Seed) : ℕ :=
  (traceAt cfg profile cells j seed).charged

def listLimit {k : ℕ} (cfg : Config k) (profile : Profile k) (cells : List Cell)
    (j : Fin cells.length) (seed : Seed) : ℕ :=
  let result := run cfg profile seed cells
  let h := ((result.lists[j.val]?).getD []).length
  ⌈(k:ℝ) * max (cfg.a * h / (2*cfg.γ)) (2*cellMean profile (cells.get j))⌉₊

private instance optionMeasurable (A : Type*) : MeasurableSpace (Option A) := ⊤

private instance optionSingleton (A : Type*) : MeasurableSingletonClass (Option A) :=
  ⟨fun _ => trivial⟩

private abbrev AttemptData (k : ℕ) := ℕ × ℕ × ℕ × Option (Finset (Agent k))

private def attemptData {x : Input cfg} {i : ℕ} (t : Attempts x i) : AttemptData k :=
  (t.schedule.actualAfter,t.schedule.largest,t.schedule.charged,t.kept.map roster)

private abbrev seedChange (x : Input cfg) (seed : Seed) : Input cfg := {x with seed := seed}

private def attemptAt (x : Input cfg) (i : ℕ) (hfit : x.spentAt i≤cfg.cap) (seed : Seed) :
    Attempts (seedChange x seed) i :=
  runAttempts (seedChange x seed) i hfit

private theorem measurable_accept_roster (x : Input cfg) (i : ℕ) (hg : x.spentAt (i+1) ≤ cfg.cap) :
    Measurable (fun seed : Seed => roster (cheapest ((seedChange x seed).batch i hg))) := by
  classical
  let c := x.context i hg
  let fromLabels (p : Fin (4*2^i) → Agent k) : Finset (Agent k) :=
    if hp : Function.Injective p then
      roster (cheapest (⟨c.left,c.right,c.ordered,⟨p,hp⟩,x.cost ∘ p⟩ : ProbeStage.Batch k (2^i)))
    else ∅
  have hlabels : Measurable (fun seed : Seed => fun j => c.picked (slice seed (x.spentAt i) (2^i)) j) :=
    Measurable.of_eval fun j => (ProbeBatchReplay.measurable_picked c j).comp (measurable_slice _ _)
  have h := (measurable_of_countable fromLabels).comp hlabels
  convert h using 1
  funext seed
  simp only [Function.comp_apply,fromLabels,dite_eq_left (c.picked _).injective]
  rfl

private theorem attempt_fit_step (x : Input cfg) (i : ℕ) (hg : x.spentAt (i+1)≤cfg.cap) :
    cfg.cap-x.spentAt (i+1)<cfg.cap-x.spentAt i := by
  have hp : 0<(2:ℕ)^i := by positivity
  rw [x.spentAt_succ] at hg ⊢
  omega

set_option maxHeartbeats 5000000 in
private theorem measurable_attemptData (x : Input cfg) (i : ℕ) (hfit : x.spentAt i≤cfg.cap) :
    Measurable (fun seed : Seed => attemptData (attemptAt x i hfit seed)) := by
  classical
  suffices ∀ b : ℕ, ∀ i (hfit : x.spentAt i≤cfg.cap), cfg.cap-x.spentAt i≤b →
      Measurable (fun seed : Seed => attemptData (attemptAt x i hfit seed)) from
    this _ i hfit le_rfl
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro i hfit hb
    by_cases hg : x.spentAt (i+1)≤cfg.cap
    · let E : Set Seed := {seed | (seedChange x seed).decision i hg = false}
      letI : DecidablePred (·∈E) := Classical.decPred _
      have hE : MeasurableSet E := by
        have hS := measurable_slice (x.spentAt i) (2^i)
        have hR := ProbeBatchReplay.measurable_rejected (x.context i hg) x.cost cfg.a cfg.γ
        exact hS hR
      have hr := ih _ ((attempt_fit_step x i hg).trans_le hb) (i+1) hg le_rfl
      have hs : Measurable (fun seed : Seed => (x.spentAt (i+1),(2:ℕ)^i,ProbeSchedule.chargeBefore (i+1),
          some (roster (cheapest ((seedChange x seed).batch i hg))))) :=
        measurable_const.prodMk (measurable_const.prodMk
          (measurable_const.prodMk ((measurable_of_countable
            (fun f : Finset (Agent k) => some f)).comp (measurable_accept_roster x i hg))))
      have hBranch : Measurable (fun seed : Seed => if seed∈E then
          attemptData (attemptAt x (i+1) hg seed)
        else (x.spentAt (i+1),(2:ℕ)^i,ProbeSchedule.chargeBefore (i+1),
          some (roster (cheapest ((seedChange x seed).batch i hg))))) :=
        Measurable.ite (p := fun seed => seed∈E) hE hr hs
      convert hBranch using 1
      funext seed
      unfold attemptAt
      have hsFit : (seedChange x seed).spentAt (i+1)≤cfg.cap := hg
      rw [runAttempts.eq_1 (seedChange x seed) i hfit,dite_eq_left hsFit]
      let y := seedChange x seed
      by_cases hd : y.decision i hg = true
      · have hE' : seed ∉ E := by
          change y.decision i hg ≠ false
          rw [hd]
          decide
        simp [hd,hE',y,attemptData,Attempts.schedule,Attempts.kept,
          ProbeSchedule.Trace.actualAfter,ProbeSchedule.Trace.largest,ProbeSchedule.Trace.charged,
          Input.spentAt]
      · have hE' : seed ∈ E := Bool.eq_false_iff.mpr hd
        simp [hd,hE',y,attemptData,Attempts.schedule,Attempts.kept,attemptAt]
    · have he : (fun seed : Seed => attemptData (attemptAt x i hfit seed)) =
          fun _ => (x.spentAt i,(2:ℕ)^i,ProbeSchedule.chargeBefore (i+1),none) := by
        funext seed
        unfold attemptAt
        have hsFit : ¬(seedChange x seed).spentAt (i+1)≤cfg.cap := hg
        rw [runAttempts.eq_1 (seedChange x seed) i hfit,dite_eq_right hsFit]
        rfl
      rw [he]
      exact measurable_const

private theorem slice_eq_prefix (seed seed' : Seed) (start size : ℕ)
    (hs : ∀ j < start+4*size, seed' j = seed j) :
    slice seed' start size = slice seed start size := by
  funext j
  exact hs _ (Nat.add_lt_add_left j.isLt _)

private theorem batch_eq_prefix (x : Input cfg) (i : ℕ) (hg : x.spentAt (i+1)≤cfg.cap)
    (seed' : Seed) (hs : ∀ j < x.spentAt (i+1), seed' j=x.seed j) :
    (seedChange x seed').batch i hg = x.batch i hg := by
  have he : slice seed' (x.spentAt i) (2^i) = slice x.seed (x.spentAt i) (2^i) :=
    slice_eq_prefix _ _ _ _ (x.spentAt_succ i ▸ hs)
  unfold Input.batch
  change ProbeBatchReplay.run (x.context i hg) x.cost (slice seed' (x.spentAt i) (2^i)) = _
  rw [he]

private theorem decision_eq_prefix (x : Input cfg) (i : ℕ) (hg : x.spentAt (i+1)≤cfg.cap)
    (seed' : Seed) (hs : ∀ j < x.spentAt (i+1), seed' j=x.seed j) :
    (seedChange x seed').decision i hg=x.decision i hg := by
  unfold Input.decision
  rw [batch_eq_prefix x i hg seed' hs]

private theorem stable_attemptData (x : Input cfg) {i : ℕ} (t : Attempts x i)
    (hfit : x.spentAt i≤cfg.cap) (seed' : Seed)
    (hAgree : ∀ j<t.schedule.actualAfter, seed' j=x.seed j) :
    attemptData (attemptAt x i hfit seed') = attemptData t := by
  induction t with
  | blocked i hi ho =>
    unfold attemptAt
    have hNo : ¬(seedChange x seed').spentAt (i+1)≤cfg.cap := not_le_of_gt ho
    rw [runAttempts.eq_1 (seedChange x seed') i hfit,dite_eq_right hNo]
    rfl
  | accepted i hg hd =>
    have hSlice : (seedChange x seed').batch i hg=x.batch i hg :=
      batch_eq_prefix x i hg seed' hAgree
    have hDec : (seedChange x seed').decision i hg=true :=
      (decision_eq_prefix x i hg seed' hAgree).trans hd
    unfold attemptAt
    have hg' : (seedChange x seed').spentAt (i+1)≤cfg.cap := hg
    rw [runAttempts.eq_1 (seedChange x seed') i hfit,dite_eq_left hg',dite_eq_left hDec]
    simp only [attemptData,Attempts.schedule,Attempts.kept,Option.map_some,hSlice]
  | retry i hg hf more ih =>
    have hSmall : x.spentAt (i+1)≤more.schedule.actualAfter :=
      more.spend_eq ▸ Nat.le_add_right _ _
    have hDec : (seedChange x seed').decision i hg=false :=
      (decision_eq_prefix x i hg seed' (fun j hj => hAgree j (hj.trans_le hSmall))).trans hf
    have he : (seedChange x seed').decision i hg ≠ true := by rw [hDec]; decide
    unfold attemptAt
    have hg' : (seedChange x seed').spentAt (i+1)≤cfg.cap := hg
    rw [runAttempts.eq_1 (seedChange x seed') i hfit,dite_eq_left hg',dite_eq_right he]
    exact ih hg hAgree

private theorem cursor_eq {s t : Cursor cfg} (hu : s.used=t.used) (hs : s.spent=t.spent) : s=t := by
  cases s
  cases t
  cases hu
  cases hs
  rfl

private instance cursorCountable : Countable (Cursor cfg) :=
  (show Function.Injective (fun s : Cursor cfg => (s.used,s.spent)) from
    fun _ _ h => cursor_eq (congrArg Prod.fst h) (congrArg Prod.snd h)).countable

private instance cursorMeasurable : MeasurableSpace (Cursor cfg) := ⊤

private instance cursorSingleton : MeasurableSingletonClass (Cursor cfg) :=
  ⟨fun _ => trivial⟩

private def readNext (s : Cursor cfg) (data : AttemptData k) : Option (Cursor cfg) :=
  data.2.2.2.bind fun new =>
    if h : (s.used ∪ new).card≤data.1 ∧ data.1≤cfg.cap then
      some ⟨s.used∪new,data.1,h.1,h.2⟩
    else none

private theorem readNext_none {x : Input cfg} (t : Attempts x 0) (h : t.kept=none) :
    readNext x.cursor (attemptData t) = none := by
  simp [readNext,attemptData,h]

private theorem readNext_some {x : Input cfg} (t : Attempts x 0) (out : List (Row k))
    (h : t.kept=some out) :
    readNext x.cursor (attemptData t) = some (t.advance out h) := by
  have hfit := (t.advance out h).fits
  have hused := (t.advance out h).used_le
  change t.schedule.actualAfter≤cfg.cap at hfit
  change (x.cursor.used∪roster out).card≤t.schedule.actualAfter at hused
  have hBoth : (x.cursor.used∪roster out).card≤t.schedule.actualAfter ∧
      t.schedule.actualAfter≤cfg.cap := ⟨hused,hfit⟩
  simp only [readNext,attemptData,h,Option.map_some,Option.bind_some,dite_eq_left hBoth]
  congr 1

private theorem spent_initial (x : Input cfg) : x.spentAt 0≤cfg.cap := by
  simpa [Input.spentAt,ProbeSchedule.chargeBefore] using x.cursor.fits

private def atInput (profile : Profile k) (cell : Cell) (s : Cursor cfg) (seed : Seed) : Input cfg :=
  ⟨s,cell,profile,seed⟩

private def atAttempt (profile : Profile k) (cell : Cell) (s : Cursor cfg) (seed : Seed) :
    Attempts (atInput profile cell s seed) 0 :=
  runAttempts (atInput profile cell s seed) 0 (spent_initial _)

private def nextCursor (profile : Profile k) (cell : Cell) (s : Cursor cfg) (seed : Seed) :
    Option (Cursor cfg) := readNext s (attemptData (atAttempt profile cell s seed))

private theorem measurable_nextCursor (profile : Profile k) (cell : Cell) (s : Cursor cfg) :
    Measurable (nextCursor profile cell s) := by
  let x := atInput profile cell s (fun _ => 0)
  exact (measurable_of_countable (readNext s)).comp (measurable_attemptData x 0 (spent_initial x))

private theorem next_spent (profile : Profile k) (cell : Cell) (s t : Cursor cfg) (seed : Seed)
    (h : nextCursor profile cell s seed = some t) :
    t.spent = (atAttempt profile cell s seed).schedule.actualAfter ∧ s.spent≤t.spent := by
  let a := atAttempt profile cell s seed
  change readNext s (attemptData a) = some t at h
  cases he : a.kept with
  | none =>
    have hf : readNext s (attemptData a)=none := readNext_none a he
    rw [hf] at h
    cases h
  | some out =>
    have hf : readNext s (attemptData a)=some (a.advance out he) := readNext_some a out he
    rw [hf] at h
    have ht := Option.some.inj h
    subst t
    refine ⟨rfl,?_⟩
    have he' : s.spent+a.rows.length=a.schedule.actualAfter := a.spend_zero
    change s.spent≤a.schedule.actualAfter
    rw [← he']
    exact Nat.le_add_right _ _

private theorem stable_next (profile : Profile k) (cell : Cell) (s t : Cursor cfg) (seed seed' : Seed)
    (h : nextCursor profile cell s seed = some t)
    (hAgree : ∀ j < t.spent, seed' j=seed j) :
    nextCursor profile cell s seed' = some t := by
  let x := atInput profile cell s seed
  let a := atAttempt profile cell s seed
  have hSpend := (next_spent profile cell s t seed h).1
  have he := stable_attemptData x a (spent_initial x) seed'
    (fun j hj => hAgree j (hSpend.symm ▸ hj))
  change readNext s (attemptData (attemptAt x 0 (spent_initial x) seed')) = some t
  rw [he]
  exact h

private def reachedBefore (profile : Profile k) (seed : Seed) :
    List Cell → Cursor cfg → Option (Cursor cfg)
  | [], s => some s
  | cell::rest, s => (nextCursor profile cell s seed).bind (reachedBefore profile seed rest)

private theorem measurable_reachedBefore (profile : Profile k) (cells : List Cell) (s : Cursor cfg) :
    Measurable (fun seed : Seed => reachedBefore profile seed cells s) := by
  induction cells generalizing s with
  | nil => exact measurable_const
  | cons cell rest ih =>
    have hh : Measurable (fun z : Option (Cursor cfg) × Seed =>
        z.1.bind (reachedBefore profile z.2 rest)) := by
      apply measurable_from_prod_countable_right
      intro r
      cases r with
      | none => exact measurable_const
      | some u => exact ih u
    exact hh.comp ((measurable_nextCursor profile cell s).prodMk measurable_id)

private theorem before_spent (profile : Profile k) (cells : List Cell) (seed : Seed)
    (s t : Cursor cfg) (h : reachedBefore profile seed cells s = some t) : s.spent≤t.spent := by
  induction cells generalizing s with
  | nil =>
    change some s = some t at h
    cases h
    exact le_rfl
  | cons c cs ih =>
    cases he : nextCursor profile c s seed with
    | none => simp [reachedBefore,he] at h
    | some u =>
      have h' : reachedBefore profile seed cs u = some t := by simpa [reachedBefore,he] using h
      exact (next_spent profile c s u seed he).2.trans (ih u h')

private theorem stable_reachedBefore (profile : Profile k) (cells : List Cell) (seed seed' : Seed)
    (s t : Cursor cfg) (h : reachedBefore profile seed cells s = some t)
    (hAgree : ∀ j < t.spent, seed' j=seed j) :
    reachedBefore profile seed' cells s=some t := by
  induction cells generalizing s with
  | nil => exact h
  | cons c cs ih =>
    cases he : nextCursor profile c s seed with
    | none => simp [reachedBefore,he] at h
    | some u =>
      have h' : reachedBefore profile seed cs u=some t := by simpa [reachedBefore,he] using h
      have hs := before_spent profile cs seed u t h'
      have hNext := stable_next profile c s u seed seed' he (fun j hj => hAgree j (hj.trans_le hs))
      simpa [reachedBefore,hNext] using ih u h'

private def fillSeed (d : ℕ) (x : Fin d → Point) (i : ℕ) : Point :=
  if hi : i<d then x ⟨i,hi⟩ else 0

private theorem measurable_fillSeed (d : ℕ) : Measurable (fillSeed d) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i<d
  · simpa [fillSeed,hi] using
      (measurable_pi_apply (⟨i,hi⟩ : Fin d) : Measurable fun x : Fin d → Point => x ⟨i,hi⟩)
  · simp [fillSeed,hi]

private theorem before_prefix (profile : Profile k) (cells : List Cell) (s t : Cursor cfg) :
    PrefixEvent t.spent {seed | reachedBefore profile seed cells s=some t} := by
  let E : Set Seed := {seed | reachedBefore profile seed cells s=some t}
  have hE : MeasurableSet E :=
    measurable_reachedBefore profile cells s (measurableSet_singleton (some t))
  let A := fillSeed t.spent ⁻¹' E
  refine ⟨A,measurable_fillSeed _ hE,?_⟩
  ext seed
  have hEq : ∀ j < t.spent, fillSeed t.spent (seedPrefix t.spent seed) j=seed j := by
    intro j hj
    simp [fillSeed,hj,seedPrefix]
  change reachedBefore profile seed cells s=some t ↔
    reachedBefore profile (fillSeed t.spent (seedPrefix t.spent seed)) cells s=some t
  constructor
  · exact fun h => stable_reachedBefore profile cells seed _ s t h hEq
  · exact fun h => stable_reachedBefore profile cells _ seed s t h (fun j hj => (hEq j hj).symm)

private def traceFrom (profile : Profile k) (cells : List Cell) (s : Cursor cfg) (seed : Seed)
    (j : ℕ) : ProbeSchedule.Trace cfg.cap :=
  (((runCells profile seed s cells).traces)[j]?).getD (.unreached 0 (Nat.zero_le _))

private theorem traceAt_eq_traceFrom (cfg : Config k) (profile : Profile k) (cells : List Cell)
    (seed : Seed) (j : Fin cells.length) :
    traceAt cfg profile cells j seed = traceFrom profile cells (Cursor.initial cfg) seed j.val := by
  let r := run cfg profile seed cells
  have hj : j.val<r.traces.length := r.trace_count.symm ▸ j.isLt
  change r.traces.get (j.cast r.trace_count.symm) = (r.traces[j.val]?).getD _
  rw [List.getElem?_eq_getElem hj,Option.getD_some]
  rfl

private theorem traces_cons_none (profile : Profile k) (cell : Cell) (cells : List Cell)
    (s : Cursor cfg) (seed : Seed) (h : (atAttempt profile cell s seed).kept = none) :
    (runCells profile seed s (cell::cells)).traces =
      let a := atAttempt profile cell s seed
      a.schedule :: List.replicate cells.length
        (.unreached a.schedule.actualAfter (ProbeSchedule.actual_le_cap a.schedule)) := by
  rw [runCells]
  split
  · rfl
  · rename_i v hv
    have he : (atAttempt profile cell s seed).kept = some v := hv
    rw [h] at he
    cases he

private theorem traces_cons_some (profile : Profile k) (cell : Cell) (cells : List Cell)
    (s : Cursor cfg) (seed : Seed) (rows : List (Row k))
    (h : (atAttempt profile cell s seed).kept = some rows) :
    (runCells profile seed s (cell::cells)).traces =
      let a := atAttempt profile cell s seed
      a.schedule :: (runCells profile seed (a.advance rows h) cells).traces := by
  rw [runCells]
  split
  · rename_i hNone
    have he : (atAttempt profile cell s seed).kept = none := hNone
    rw [h] at he
    cases he
  · rename_i v hv
    have he : (atAttempt profile cell s seed).kept = some v := hv
    obtain rfl := Option.some.inj (he.symm.trans h)
    rfl

private theorem before_cons (profile : Profile k) (cell : Cell) (cells : List Cell) (s : Cursor cfg)
    (seed : Seed) (j : ℕ) :
    reachedBefore profile seed ((cell::cells).take (j+1)) s =
      (nextCursor profile cell s seed).bind (reachedBefore profile seed (cells.take j)) := rfl

private theorem trace_reached (profile : Profile k) (cells : List Cell) (s t : Cursor cfg)
    (seed : Seed) (j : ℕ) (hj : j<cells.length)
    (he : reachedBefore profile seed (cells.take j) s=some t) :
    traceFrom profile cells s seed j=(atAttempt profile (cells.get ⟨j,hj⟩) t seed).schedule := by
  induction cells generalizing s j with
  | nil => simp at hj
  | cons cell cells ih =>
    cases j with
    | zero =>
      change some s=some t at he
      have he' := Option.some.inj he
      subst t
      change traceFrom profile (cell::cells) s seed 0 = (atAttempt profile cell s seed).schedule
      cases h : (atAttempt profile cell s seed).kept with
      | none => simp [traceFrom,traces_cons_none profile cell cells s seed h]
      | some rows => simp [traceFrom,traces_cons_some profile cell cells s seed rows h]
    | succ j =>
      rw [before_cons] at he
      let a := atAttempt profile cell s seed
      cases h : a.kept with
      | none =>
        have hn : nextCursor profile cell s seed=none := readNext_none a h
        rw [hn] at he
        cases he
      | some rows =>
        have hn : nextCursor profile cell s seed=some (a.advance rows h) := readNext_some a rows h
        rw [hn,Option.bind_some] at he
        have hj' : j<cells.length := by simpa using hj
        have hr := traces_cons_some profile cell cells s seed rows h
        simpa [traceFrom,hr] using ih (a.advance rows h) j hj' he

private theorem trace_unreached (profile : Profile k) (cells : List Cell) (s : Cursor cfg)
    (seed : Seed) (j : ℕ) (hj : j<cells.length)
    (he : reachedBefore profile seed (cells.take j) s=none) :
    (traceFrom profile cells s seed j).largest=0 ∧
      (traceFrom profile cells s seed j).charged=0 := by
  induction cells generalizing s j with
  | nil => simp at hj
  | cons cell cells ih =>
    cases j with
    | zero => cases he
    | succ j =>
      rw [before_cons] at he
      let a := atAttempt profile cell s seed
      cases h : a.kept with
      | none =>
        have hr := traces_cons_none profile cell cells s seed h
        have hj' : j<cells.length := by simpa using hj
        simp [traceFrom,hr,List.getElem?_replicate,hj',ProbeSchedule.Trace.largest,ProbeSchedule.Trace.charged]
      | some rows =>
        have hn : nextCursor profile cell s seed=some (a.advance rows h) := readNext_some a rows h
        rw [hn,Option.bind_some] at he
        have hj' : j<cells.length := by simpa using hj
        have hr := traces_cons_some profile cell cells s seed rows h
        simpa [traceFrom,hr] using ih (a.advance rows h) j hj' he

private def traceCounts {cfg : Config k} (profile : Profile k) (cells : List Cell)
    (j : Fin cells.length) (z : Option (Cursor cfg) × Seed) : ℕ × ℕ :=
  match z.1 with
  | none => (0,0)
  | some s =>
    let d := attemptData (atAttempt profile (cells.get j) s z.2)
    (d.2.1,d.2.2.1)

private theorem measurable_traceCounts {cfg : Config k} (profile : Profile k) (cells : List Cell)
    (j : Fin cells.length) : Measurable (traceCounts (cfg := cfg) profile cells j) := by
  apply measurable_from_prod_countable_right
  intro s
  cases s with
  | none => exact measurable_const
  | some s =>
    let x := atInput profile (cells.get j) s (fun _ => 0)
    have hd := measurable_attemptData x 0 (spent_initial x)
    exact hd.snd.fst.prodMk hd.snd.snd.fst

private theorem measurable_tracePair (cfg : Config k) (profile : Profile k) (cells : List Cell)
    (j : Fin cells.length) :
    Measurable (fun seed : Seed =>
      ((traceAt cfg profile cells j seed).largest,chargeAt cfg profile cells j seed)) := by
  have hm := (measurable_traceCounts (cfg := cfg) profile cells j).comp
    ((measurable_reachedBefore profile (cells.take j.val) (Cursor.initial cfg)).prodMk measurable_id)
  convert hm using 1
  funext seed
  rw [show chargeAt cfg profile cells j seed = (traceAt cfg profile cells j seed).charged from rfl,
    traceAt_eq_traceFrom]
  cases h : reachedBefore profile seed (cells.take j.val) (Cursor.initial cfg) with
  | none =>
    obtain ⟨h₁,h₂⟩ := trace_unreached profile cells (Cursor.initial cfg) seed j.val j.isLt h
    simp [Function.comp_apply,traceCounts,h,h₁,h₂]
  | some s =>
    have he := trace_reached profile cells (Cursor.initial cfg) s seed j.val j.isLt h
    simp [Function.comp_apply,traceCounts,h,he,attemptData]

private theorem trace_largest_reached (t : ProbeSchedule.Trace cfg.cap) (hn : t.largest≠0) :
    t.status t.largest ≠ .unreached := by
  cases t with
  | unreached prior hp => exact (hn rfl).elim
  | accepted prior i hp =>
    simp [ProbeSchedule.Trace.status,ProbeSchedule.Trace.largest,ProbeSchedule.statusUntil]
  | blocked prior i hp ho =>
    simp [ProbeSchedule.Trace.status,ProbeSchedule.Trace.largest,ProbeSchedule.statusUntil]

private theorem early_failed (t : ProbeSchedule.Trace cfg.cap) (j : ℕ) (h : 2^j<t.largest) :
    t.status (2^j) = .failed := by
  have hf (i : ℕ) (hi : (2:ℕ)^j < 2^i) : j < i := by
    by_contra! hn
    exact (not_lt_of_ge (pow_le_pow_right₀ (by decide : (1:ℕ)≤2) hn)) hi
  cases t with
  | unreached prior hp => exact (Nat.not_lt_zero _ h).elim
  | accepted prior i hp =>
    simp [ProbeSchedule.Trace.status,ProbeSchedule.statusUntil,
      hf i h]
  | blocked prior i hp ho =>
    simp [ProbeSchedule.Trace.status,ProbeSchedule.statusUntil,
      hf i h]

private theorem reached_top_rejections (x : Input cfg) (seed : Seed) (i : ℕ)
    (t : Attempts (seedChange x seed) 0)
    (h : t.schedule.largest = 2^(i+1)) :
    seed ∈ reaches x i ∩ rejectedAt x i := by
  have hLast : t.schedule.status (2^(i+1)) ≠ .unreached := by
    rw [← h]
    exact trace_largest_reached _ (by rw [h]; positivity)
  refine ⟨mem_iInter.2 fun j => ?_, t.predecessor_record i hLast⟩
  have hs : t.schedule.status (2^j.val) = .failed := by
    apply early_failed
    rw [h]
    exact pow_lt_pow_right₀ (by decide : (1:ℕ)<2) (j.isLt.trans (Nat.lt_succ_self _))
  exact t.failure_record (Nat.zero_le _) hs

private theorem mean_nonneg (profile : Profile k) (cell : Cell) : 0≤cellMean profile cell := by
  unfold cellMean ProbePool.meanCost CakeMeasure.eval
  exact div_nonneg (Finset.sum_nonneg fun i _ => measureReal_nonneg) (Nat.cast_nonneg k)

private theorem trace_tail (cfg : Config k) (profile : Profile k) (cells : List Cell)
    (ha : 0<cfg.a) (hγ : 0<cfg.γ) (j : Fin cells.length) :
    let B := ProbeMoments.baseSize cfg.γ cfg.a (cellMean profile (cells.get j))
    ∀ h : ℕ, 2*B < h →
      seedLaw {seed | (traceAt cfg profile cells j seed).largest = h} ≤ (2 : ℝ≥0∞)⁻¹^h := by
  dsimp only
  let B := ProbeMoments.baseSize cfg.γ cfg.a (cellMean profile (cells.get j))
  intro h hh
  change 2*B < h at hh
  have hB : 1≤B := le_max_left _ _
  have hh₀ : 0<h := by omega
  let H (seed : Seed) := (traceAt cfg profile cells j seed).largest
  have hm : Measurable H := (measurable_tracePair cfg profile cells j).fst
  let entry := Cursor.initial cfg
  let priorCells := cells.take j.val
  let seen (s : Cursor cfg) : Set Seed := {seed | reachedBefore profile seed priorCells entry=some s}
  have hSeen (s : Cursor cfg) : PrefixEvent s.spent (seen s) :=
    before_prefix profile priorCells entry s
  have matchSeen (seed : Seed) (he : H seed=h) : ∃ s, seed∈seen s := by
    cases hs : reachedBefore profile seed priorCells entry with
    | none =>
      have hzero := trace_unreached profile cells entry seed j.val j.isLt hs
      have hE := traceAt_eq_traceFrom cfg profile cells seed j
      have hz : H seed=0 := congrArg ProbeSchedule.Trace.largest hE |>.trans hzero.1
      omega
    | some s => exact ⟨s,hs⟩
  by_cases hdy : ∃ i : ℕ, h=2^(i+1)
  · obtain ⟨i,hei⟩ := hdy
    have hBase : B≤2^i := by rw [hei,pow_succ] at hh; omega
    have hfg : Set.PairwiseDisjoint (Set.univ : Set (Cursor cfg)) seen := by
      intro s _ t _ hn
      change Disjoint (seen s) (seen t)
      rw [Set.disjoint_left]
      intro seed hs ht
      exact hn (Option.some.inj (hs.symm.trans ht))
    have helim (s : Cursor cfg) (seed : Seed)
        (hs : seed∈seen s) (ht : H seed=h) :
        seed ∈ reaches (atInput profile (cells.get j) s (fun _ => 0)) i ∩
          rejectedAt (atInput profile (cells.get j) s (fun _ => 0)) i := by
      let x := atInput profile (cells.get j) s (fun _ => 0)
      let t := atAttempt profile (cells.get j) s seed
      have hEq := (traceAt_eq_traceFrom cfg profile cells seed j).trans
        (trace_reached profile cells entry s seed j.val j.isLt hs)
      have hv : t.schedule.largest=2^(i+1) :=
        (congrArg ProbeSchedule.Trace.largest hEq).symm.trans (ht.trans hei)
      exact reached_top_rejections x seed i t hv
    have hPow : (4:ℝ≥0∞)⁻¹^(2^i)=(2:ℝ≥0∞)⁻¹^h := by
      rw [hei,pow_succ,mul_comm (2^i : ℕ) 2,pow_mul]
      have he : (4:ℝ≥0∞)⁻¹=((2:ℝ≥0∞)⁻¹)^2 := by
        rw [← ENNReal.inv_pow]
        norm_num
      rw [he]
    have hbound (s : Cursor cfg) :
        seedLaw (seen s ∩ {seed | H seed=h}) ≤ seedLaw (seen s)*(2:ℝ≥0∞)⁻¹^h := by
      let x := atInput profile (cells.get j) s (fun _ => 0)
      have hf : seen s ∩ {seed | H seed=h} ⊆ (seen s ∩ reaches x i) ∩ rejectedAt x i := by
        intro seed h'
        have ht := helim s seed h'.1 h'.2
        exact ⟨⟨h'.1,ht.1⟩,ht.2⟩
      calc
        _ ≤ seedLaw ((seen s ∩ reaches x i) ∩ rejectedAt x i) := measure_mono hf
        _ ≤ seedLaw (seen s ∩ reaches x i) * (4 : ℝ≥0∞)⁻¹ ^ (2^i) :=
          reached_rejection_mass x i (hSeen s) ha hγ hBase
        _ ≤ _ := by
          rw [hPow]
          gcongr <;> exact inter_subset_left
    have hUnion : {seed | H seed=h} = ⋃ s, seen s ∩ {seed | H seed=h} := by
      ext seed
      constructor
      · intro ht
        obtain ⟨s,hs⟩ := matchSeen seed ht
        exact mem_iUnion.2 ⟨s,hs,ht⟩
      · intro ht
        obtain ⟨s,_,ht⟩ := mem_iUnion.1 ht
        exact ht
    have hd : Pairwise (Function.onFun Disjoint (fun s => seen s ∩ {seed | H seed=h})) :=
      fun s t hn => (hfg (mem_univ s) (mem_univ t) hn).mono inter_subset_left inter_subset_left
    rw [hUnion,measure_iUnion hd fun s => (hSeen s).measurable.inter (hm (measurableSet_singleton h))]
    calc
      _ ≤ ∑' s,seedLaw (seen s)*(2:ℝ≥0∞)⁻¹^h := ENNReal.tsum_le_tsum hbound
      _ = (∑' s,seedLaw (seen s))*(2:ℝ≥0∞)⁻¹^h := ENNReal.tsum_mul_right
      _ = seedLaw (⋃ s,seen s)*(2:ℝ≥0∞)⁻¹^h := by
        rw [measure_iUnion (fun s t hn => hfg (mem_univ s) (mem_univ t) hn)
          (fun s => (hSeen s).measurable)]
      _ ≤ 1*(2:ℝ≥0∞)⁻¹^h := by
        have hd : seedLaw (⋃ s,seen s)≤1 := by
          have he := measure_mono (μ := seedLaw) (subset_univ (⋃ s,seen s))
          simpa only [measure_univ] using he
        exact mul_le_mul_of_nonneg_right hd zero_le
      _ = _ := one_mul _
  · have he : {seed | H seed=h} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro seed hs
      rcases ProbeSchedule.charged_trace (traceAt cfg profile cells j seed) with hz | hp
      · change H seed=h at hs
        have he : H seed=0 := hz.1
        omega
      · obtain ⟨i,hi⟩ := hp.1
        have he : h=2^i := hs.symm.trans hi
        cases i with
        | zero =>
          simp at he
          omega
        | succ i => exact hdy ⟨i,he⟩
    change seedLaw {seed | H seed=h}≤_
    simp [he]

/-- The first and third moments hold for each cell, including a blocked batch and unreached cells. -/
theorem cellMoments (cfg : Config k) (profile : Profile k) (cells : List Cell)
    (weights : Fin k → ℝ) (hw : TrialTest.WeightsValid weights cfg.a) (hγ : 0<cfg.γ)
    (C₁ C₃ : ℝ) (h₁ : ProbeMoments.probeConstant 1≤C₁) (h₃ : ProbeMoments.probeConstant 3≤C₃) :
    ∀ j : Fin cells.length,
      Measurable (chargeAt cfg profile cells j) ∧
      (∫⁻ seed, (chargeAt cfg profile cells j seed : ℝ≥0∞) ∂seedLaw) ≤
        ENNReal.ofReal (C₁ * (1+cfg.γ*k*cellMean profile (cells.get j))) ∧
      (∫⁻ seed, (chargeAt cfg profile cells j seed : ℝ≥0∞)^3 ∂seedLaw) ≤
        ENNReal.ofReal (C₃ * (1+cfg.γ*k*cellMean profile (cells.get j))^3) := by
  intro j
  let H := fun seed => (traceAt cfg profile cells j seed).largest
  let N := chargeAt cfg profile cells j
  have hm := measurable_tracePair cfg profile cells j
  exact ⟨hm.snd,ProbeMoments.burnt_probe_moments seedLaw weights cfg.a cfg.γ
    (cellMean profile (cells.get j)) C₁ C₃ hw.1 hγ.le (mean_nonneg profile _) hw.2.1 hw.2.2
    h₁ h₃ H N hm.fst hm.snd
    (fun seed => ProbeSchedule.charged_trace (traceAt cfg profile cells j seed))
    (trace_tail cfg profile cells hw.1 hγ j)⟩

private theorem kept_spending {x : Input cfg} {i : ℕ} (t : Attempts x i) (out : List (Row k))
    (h : t.kept=some out) :
    x.cursor.spent+t.schedule.charged=t.schedule.actualAfter := by
  induction t with
  | blocked => simp [Attempts.kept] at h
  | accepted => rfl
  | retry i hg hf t ih => exact ih h

private theorem blocked_overspend {x : Input cfg} {i : ℕ} (t : Attempts x i) (h : t.kept=none) :
    cfg.cap<x.cursor.spent+t.schedule.charged := by
  induction t with
  | blocked i hfits hover => exact hover
  | accepted => simp [Attempts.kept] at h
  | retry i hg hf t ih => exact ih h

private theorem fields_cons_none (profile : Profile k) (cell : Cell) (cells : List Cell)
    (s : Cursor cfg) (seed : Seed) (h : (atAttempt profile cell s seed).kept=none) :
    (runCells profile seed s (cell::cells)).stopped=true := by
  rw [runCells]
  split
  · rfl
  · rename_i rows hRows
    have he : (atAttempt profile cell s seed).kept = some rows := hRows
    rw [h] at he
    cases he

private theorem fields_cons_some (profile : Profile k) (cell : Cell) (cells : List Cell)
    (s : Cursor cfg) (seed : Seed) (rows : List (Row k))
    (h : (atAttempt profile cell s seed).kept=some rows) :
    let a := atAttempt profile cell s seed
    let r := runCells profile seed s (cell::cells)
    let tail := runCells profile seed (a.advance rows h) cells
    r.stopped=tail.stopped ∧ r.actualAfter=tail.actualAfter ∧ r.lists=rows::tail.lists := by
  dsimp only
  rw [runCells]
  split
  · rename_i hNone
    have he : (atAttempt profile cell s seed).kept = none := hNone
    rw [h] at he
    cases he
  · rename_i other hRows
    have he : (atAttempt profile cell s seed).kept = some other := hRows
    obtain rfl := Option.some.inj (he.symm.trans h)
    exact ⟨rfl,rfl,rfl⟩

private def tracedBill {s : Cursor cfg} {cells : List Cell} (r : Result s cells) : ℕ :=
  (r.traces.map ProbeSchedule.Trace.charged).sum

private theorem budget_pathwise (profile : Profile k) (cells : List Cell)
    (seed : Seed) (s : Cursor cfg) :
    let r := runCells profile seed s cells
    (r.stopped=true → cfg.cap<s.spent+tracedBill r) ∧
      (r.stopped=false → s.spent+tracedBill r=r.actualAfter) := by
  induction cells generalizing s with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun _ => rfl⟩
  | cons cell cells ih =>
    let a := atAttempt profile cell s seed
    cases ho : a.kept with
    | none =>
      have hs := fields_cons_none profile cell cells s seed ho
      refine ⟨fun _ => ?_,fun hf => ?_⟩
      · unfold tracedBill
        rw [traces_cons_none profile cell cells s seed ho]
        have hO : cfg.cap<s.spent +(atAttempt profile cell s seed).schedule.charged :=
          blocked_overspend a ho
        simpa [ProbeSchedule.Trace.charged] using hO
      · rw [hs] at hf
        contradiction
    | some rows =>
      let next := a.advance rows ho
      have h := fields_cons_some profile cell cells s seed rows ho
      have he : s.spent+a.schedule.charged=next.spent := kept_spending a rows ho
      have hBill : s.spent+tracedBill (runCells profile seed s (cell::cells)) =
          next.spent+tracedBill (runCells profile seed next cells) := by
        unfold tracedBill
        rw [traces_cons_some profile cell cells s seed rows ho]
        change s.spent+(a.schedule.charged+_) = _
        rw [← Nat.add_assoc,he]
        rfl
      refine ⟨fun hs => ?_,fun hs => ?_⟩
      · rw [hBill]
        exact (ih next).1 (h.1.symm.trans hs)
      · rw [hBill,h.2.1]
        exact (ih next).2 (h.1.symm.trans hs)

private theorem bill_eq_fin {s : Cursor cfg} {cells : List Cell} (r : Result s cells) :
    tracedBill r = ∑ j : Fin cells.length, (r.traces.get (j.cast r.trace_count.symm)).charged := by
  let e := finCongr r.trace_count.symm
  let f (j : Fin r.traces.length) := (r.traces.get j).charged
  have hList : List.ofFn f = r.traces.map ProbeSchedule.Trace.charged := by
    change List.ofFn (ProbeSchedule.Trace.charged ∘ fun j : Fin r.traces.length => r.traces[j]) = _
    rw [← List.map_ofFn]
    exact congrArg (List.map ProbeSchedule.Trace.charged) (List.ofFn_getElem (xs := r.traces))
  unfold tracedBill
  rw [← hList,List.sum_ofFn]
  exact (e.sum_comp f).symm

private theorem length_le_charged (profile : Profile k) (cells : List Cell) (seed : Seed)
    (s : Cursor cfg) (h : (runCells profile seed s cells).stopped=false)
    (j : ℕ) (hj : j<cells.length) :
    (((runCells profile seed s cells).lists[j]?).getD []).length ≤
      (traceFrom profile cells s seed j).charged := by
  induction cells generalizing s j with
  | nil => simp at hj
  | cons cell cells ih =>
    let a := atAttempt profile cell s seed
    cases ho : a.kept with
    | none =>
      rw [fields_cons_none profile cell cells s seed ho] at h
      contradiction
    | some rows =>
      let next := a.advance rows ho
      have hf := fields_cons_some profile cell cells s seed rows ho
      have ht := traces_cons_some profile cell cells s seed rows ho
      rw [hf.2.2]
      unfold traceFrom
      rw [ht]
      cases j with
      | zero =>
        change rows.length≤a.schedule.charged
        have hSpend : s.spent+a.rows.length=a.schedule.actualAfter := a.spend_zero
        have hCharged : s.spent+a.schedule.charged=a.schedule.actualAfter := kept_spending a rows ho
        have he : a.rows.length=a.schedule.charged := Nat.add_left_cancel (hSpend.trans hCharged.symm)
        exact (a.kept_valid ho).2.2.trans he.le
      | succ j =>
        have hc : (runCells profile seed next cells).stopped=false := hf.1.symm.trans h
        have hj' : j<cells.length := by simpa using hj
        exact ih next hc j hj'

private theorem moment_constant_nonneg (q : ℕ) : 0≤ProbeMoments.probeConstant q := by
  have hs : 0≤∑' j, ProbeMoments.powerGeometric q j :=
    tsum_nonneg fun j => by unfold ProbeMoments.powerGeometric; positivity
  unfold ProbeMoments.probeConstant ProbeMoments.momentFactor
  positivity

private theorem mean_bill (cfg : Config k) (profile : Profile k) (cells : List Cell)
    (weights : Fin k → ℝ) (hw : TrialTest.WeightsValid weights cfg.a) (hγ : 0<cfg.γ)
    {C₁ : ℝ} (h₁ : ProbeMoments.probeConstant 1≤C₁)
    (hMass : (∑ j : Fin cells.length,cellMean profile (cells.get j))≤1) :
    (∫⁻ seed, ∑ j : Fin cells.length, (chargeAt cfg profile cells j seed : ℝ≥0∞) ∂seedLaw) ≤
      ENNReal.ofReal (C₁*((cells.length:ℝ)+cfg.γ*k)) := by
  have hm := cellMoments cfg profile cells weights hw hγ C₁ (ProbeMoments.probeConstant 3) h₁ le_rfl
  have hC : 0≤C₁ := (moment_constant_nonneg 1).trans h₁
  have hSum := lintegral_finsetSum (μ := seedLaw) (Finset.univ : Finset (Fin cells.length))
    (f := fun j seed => (chargeAt cfg profile cells j seed:ℝ≥0∞))
    (fun j _ => (measurable_of_countable (fun l : ℕ => (l:ℝ≥0∞))).comp (hm j).1)
  rw [hSum]
  refine (Finset.sum_le_sum fun j _ => (hm j).2.1).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity [mean_nonneg profile (cells.get j)])]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.mul_sum, Finset.sum_add_distrib,← Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left hMass (show 0≤cfg.γ*(k:ℝ) by positivity)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, mul_one] at *
  gcongr

/-- Markov bounds blocking by the expected bill with the first unaffordable batch included. -/
theorem blockedProbability (p : Parameters.RoundParameters) (hp : p.Valid)
    (hk : 2*p.g ≤ k) (cfg : Config k) (profile : Profile k) (cells : List Cell)
    (hγ : cfg.γ=p.γ) (hδ : cfg.δ=Parameters.δ) (hCells : cells.length=p.cells k)
    (weights : Fin k → ℝ) (hw : TrialTest.WeightsValid weights cfg.a)
    (hMass : (∑ j : Fin cells.length,cellMean profile (cells.get j))≤1) :
    seedLaw {seed | (run cfg profile seed cells).stopped=true} ≤ (1/100:ℝ≥0∞) := by
  let total (seed : Seed) : ℝ≥0∞ := ∑ j : Fin cells.length, (chargeAt cfg profile cells j seed : ℝ≥0∞)
  have hg : 0<cfg.γ := hγ ▸ hp.gamma_pos
  have hM := mean_bill cfg profile cells weights hw hg hp.probe_one hMass
  have hMom := cellMoments cfg profile cells weights hw hg p.C₁ p.C₃ hp.probe_one hp.probe_three
  have ht : Measurable total := Finset.measurable_sum _ fun j _ =>
    (measurable_of_countable (fun x : ℕ => (x:ℝ≥0∞))).comp (hMom j).1
  have hCapEq : cfg.cap = ⌊Parameters.δ*(k:ℝ)/4⌋₊ := by
    unfold Config.cap ProbePool.probeCap
    rw [hδ]
  have hBounds := Parameters.trial_bounds p hp hk
  have hCapPos : 0<(cfg.cap:ℝ) := by
    rw [hCapEq]
    have hδk := hBounds.delta_agents_ge
    exact (show 0<Parameters.δ*k/8 by linarith only [hδk]).trans_le hBounds.probe_floor_ge
  have hCapNat : 0<cfg.cap := by exact_mod_cast hCapPos
  have hSub : {seed | (run cfg profile seed cells).stopped=true} ⊆
      {seed | (cfg.cap:ℝ≥0∞)≤total seed} := by
    intro seed hs
    have hb := (budget_pathwise profile cells seed (Cursor.initial cfg)).1 hs
    change cfg.cap<0+tracedBill (run cfg profile seed cells) at hb
    have hBill : ((tracedBill (run cfg profile seed cells) : ℕ):ℝ≥0∞)=total seed := by
      rw [bill_eq_fin,Nat.cast_sum]
      rfl
    change (cfg.cap:ℝ≥0∞)≤total seed
    rw [← hBill]
    exact Nat.cast_le.2 (by simpa using hb.le)
  have hCapBound : p.C₁*((cells.length:ℝ)+cfg.γ*k)≤(cfg.cap:ℝ)/100 := by
    rw [hγ,hCells,hCapEq]
    exact hBounds.burnt_expected_probe_cap.le.trans hBounds.probe_markov_le
  have hMark := meas_ge_le_lintegral_div (μ := seedLaw) ht.aemeasurable
    (ε := (cfg.cap:ℝ≥0∞)) (Nat.cast_ne_zero.mpr hCapNat.ne') (by simp)
  calc
    _ ≤ _ := measure_mono hSub
    _ ≤ (∫⁻ seed,total seed ∂seedLaw)/(cfg.cap:ℝ≥0∞) := hMark
    _ ≤ ENNReal.ofReal ((cfg.cap:ℝ)/100)/(cfg.cap:ℝ≥0∞) := by
      gcongr
      exact hM.trans (ENNReal.ofReal_le_ofReal hCapBound)
    _ = (1/100:ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast cfg.cap,← ENNReal.ofReal_div_of_pos hCapPos]
      have he : ((cfg.cap:ℝ)/100)/(cfg.cap:ℝ)=1/100 := by field_simp
      rw [he,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<100)]
      norm_num

private theorem sum_cubes_three (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    (x+y+z)^3≤9*(x^3+y^3+z^3) := by
  let f : Fin 3 → ℝ := ![x,y,z]
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0≤f i := by
    intro i _
    fin_cases i <;> simp [f,hx,hy,hz]
  have h := pow_sum_le_card_mul_sum_pow hf 2
  norm_num [Fin.sum_univ_three,f] at h
  simpa only [add_assoc] using h

private theorem weight_ceiling_bound (cfg : Config k) (w : Fin k → ℝ)
    (hw : TrialTest.WeightsValid w cfg.a) : (k:ℝ)*cfg.a≤1 := by
  have hr : (∑ i : Fin k,cfg.a)≤∑ i,w i :=
    Finset.sum_le_sum (fun i _ => (hw.2.2 i).1)
  rw [hw.2.1] at hr
  simpa [Finset.sum_const,nsmul_eq_mul] using hr

private theorem listLimit_le (cfg : Config k) (profile : Profile k) (cells : List Cell)
    (w : Fin k → ℝ) (hw : TrialTest.WeightsValid w cfg.a) (hg : 0<cfg.γ)
    (j : Fin cells.length) (seed : Seed) (hs : (run cfg profile seed cells).stopped=false) :
    (1+(listLimit cfg profile cells j seed:ℝ)) ≤
      2+(chargeAt cfg profile cells j seed:ℝ)/(2*cfg.γ)+2*(k:ℝ)*cellMean profile (cells.get j) := by
  let m := cellMean profile (cells.get j)
  let h := (((run cfg profile seed cells).lists[j.val]?).getD []).length
  let N := chargeAt cfg profile cells j seed
  have hNat : h≤N := by
    have hh := length_le_charged profile cells seed (Cursor.initial cfg) hs j.val j.isLt
    unfold h N chargeAt
    rwa [traceAt_eq_traceFrom]
  have hcount : (h:ℝ)≤N := by exact_mod_cast hNat
  have ha := weight_ceiling_bound cfg w hw
  have hk : (0:ℝ)≤k := Nat.cast_nonneg _
  have hN : 0≤(N:ℝ)/(2*cfg.γ) := by positivity
  have hm : 0≤m := mean_nonneg profile _
  have hLeft : (k:ℝ)*(cfg.a*h/(2*cfg.γ)) ≤ (N:ℝ)/(2*cfg.γ) := by
    calc
      _ = (((k:ℝ)*cfg.a)*(h:ℝ))/(2*cfg.γ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (Nat.cast_nonneg h) ha).trans hcount) (by positivity)
  have hRight : (k:ℝ)*(2*m) = 2*(k:ℝ)*m := by ring
  let threshold := (k:ℝ)*max (cfg.a*h/(2*cfg.γ)) (2*m)
  have hThreshold : 0≤threshold := mul_nonneg hk ((mul_nonneg (by norm_num) hm).trans (le_max_right _ _))
  have hCeil : ((listLimit cfg profile cells j seed):ℝ) ≤ threshold+1 :=
    (Nat.ceil_lt_add_one hThreshold).le
  have hb : threshold ≤ (N:ℝ)/(2*cfg.γ)+2*(k:ℝ)*m := by
    unfold threshold
    rw [mul_max_of_nonneg _ _ hk]
    exact max_le ((hLeft.trans (le_add_of_nonneg_right (by positivity))))
      (hRight.trans_le (le_add_of_nonneg_left hN))
  linarith only [hCeil,hb]

private theorem ofReal_limit_cube {T : ℕ} (x : ℝ) (h : (1+(T:ℝ))≤x) :
    (1+(T:ℝ≥0∞))^3 ≤ ENNReal.ofReal (x^3) := by
  rw [← ENNReal.ofReal_natCast T,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by norm_num) (Nat.cast_nonneg T),
    ← ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h 3)

/-- The list limit attached to each cell can be tested using a uniformly linear cubic budget. -/
theorem cubicBudget (cfg : Config k) (profile : Profile k) (cells : List Cell)
    (weights : Fin k → ℝ) (hw : TrialTest.WeightsValid weights cfg.a)
    (hγ : 0<cfg.γ) (hγ' : cfg.γ≤1) (C₃ : ℝ)
    (h₃ : ProbeMoments.probeConstant 3≤C₃) :
    (∫⁻ seed, if (run cfg profile seed cells).stopped=false then
        ∑ j : Fin cells.length,(1+(listLimit cfg profile cells j seed:ℝ≥0∞))^3
      else 0 ∂seedLaw) ≤
    ENNReal.ofReal (9*(8*(cells.length:ℝ)+C₃/(8*cfg.γ^3)*
      (∑ j : Fin cells.length,(1+k*cellMean profile (cells.get j))^3) +
      8*(k:ℝ)^3*(∑ j : Fin cells.length,cellMean profile (cells.get j)^3))) := by
  let N := chargeAt cfg profile cells
  let m (j : Fin cells.length) := cellMean profile (cells.get j)
  let A := ENNReal.ofReal (9/(8*cfg.γ^3))
  let B (j : Fin cells.length) := ENNReal.ofReal (9*(8+8*(k:ℝ)^3*(m j)^3))
  let C (j : Fin cells.length) := 9*(8+C₃/(8*cfg.γ^3)*(1+k*m j)^3+8*(k:ℝ)^3*(m j)^3)
  let upper (j : Fin cells.length) (seed : Seed) : ℝ≥0∞ := B j + A*(N j seed:ℝ≥0∞)^3
  have hC₃ : 0≤C₃ := (moment_constant_nonneg 3).trans h₃
  have hm (j : Fin cells.length) : 0≤m j := mean_nonneg profile _
  have hp := cellMoments cfg profile cells weights hw hγ (ProbeMoments.probeConstant 1) C₃ le_rfl h₃
  have hCube (j : Fin cells.length) :
      Measurable (fun seed : Seed => (N j seed:ℝ≥0∞)^3) :=
    ((measurable_of_countable (fun d : ℕ => (d:ℝ≥0∞))).comp (hp j).1).pow_const 3
  have hMeas (j : Fin cells.length) : Measurable (upper j) :=
    measurable_const.add (measurable_const.mul (hCube j))
  have hUpper (seed : Seed) (j : Fin cells.length)
      (hs : (run cfg profile seed cells).stopped=false) :
      (1+(listLimit cfg profile cells j seed:ℝ≥0∞))^3 ≤ upper j seed := by
    let y : ℝ := (N j seed:ℝ)/(2*cfg.γ)
    let z : ℝ := 2*(k:ℝ)*m j
    have hy : 0≤y := by positivity
    have hz : 0≤z := by unfold z; positivity [hm j]
    have hL := ofReal_limit_cube _ (listLimit_le cfg profile cells weights hw hγ j seed hs)
    refine hL.trans ((ENNReal.ofReal_le_ofReal
      (sum_cubes_three 2 y z (by norm_num) hy hz)).trans ?_)
    have hr : 9*(2^3+y^3+z^3) =
        9*(8+8*(k:ℝ)^3*(m j)^3) + (9/(8*cfg.γ^3))*(N j seed:ℝ)^3 := by
      unfold y z
      field_simp [hγ.ne']
      <;> ring
    rw [hr,ENNReal.ofReal_add (by positivity [hm j]) (by positivity),
      ENNReal.ofReal_mul (show 0≤(9/(8*cfg.γ^3):ℝ) by positivity),
      ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have hFixed (j : Fin cells.length) :
      (∫⁻ seed,upper j seed ∂seedLaw) ≤ ENNReal.ofReal (C j) := by
    have hMoment := (hp j).2.2
    have hInner : 1+cfg.γ*(k:ℝ)*m j ≤ 1+(k:ℝ)*m j := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) k) hγ') (hm j)
      linarith only [h]
    have hM : (∫⁻ seed,(N j seed:ℝ≥0∞)^3 ∂seedLaw) ≤
        ENNReal.ofReal (C₃*(1+(k:ℝ)*m j)^3) := by
      apply hMoment.trans
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [hm j]) hInner _) hC₃
    unfold upper
    rw [lintegral_add_left measurable_const,lintegral_const,
      lintegral_const_mul'' _ (hCube j).aemeasurable,measure_univ,mul_one]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM zero_le)).trans ?_
    unfold C A B
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity [hm j])
      (by positivity [hm j])]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl
  calc
    _ ≤ ∫⁻ seed, ∑ j : Fin cells.length,upper j seed ∂seedLaw := by
      apply lintegral_mono
      intro seed
      change (if (run cfg profile seed cells).stopped=false then ∑ j : Fin cells.length,
        (1+(listLimit cfg profile cells j seed:ℝ≥0∞))^3 else 0) ≤ ∑ j, upper j seed
      by_cases hs : (run cfg profile seed cells).stopped=false
      · rw [ite_eq_left hs]
        exact Finset.sum_le_sum (fun j _ => hUpper seed j hs)
      · simp [hs]
    _ = ∑ j : Fin cells.length, ∫⁻ seed, upper j seed ∂seedLaw :=
      lintegral_finsetSum _ (fun j _ => hMeas j)
    _ ≤ ∑ j : Fin cells.length, ENNReal.ofReal (C j) := Finset.sum_le_sum (fun j _ => hFixed j)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by unfold C; positivity [hm j])]
      congr 1
      unfold C
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

end RandomizedProportionalCake.Upper.BurntListLaw
