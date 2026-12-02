import FairDivision.Cake.Algorithms.PhysicalArcTrial
import FairDivision.Cake.Protocol.Replay

/-! # Observed actions in a fixed-length two-claimant trial -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.WeightedTwoTrial

open MeasureTheory Set PhysicalArcTrial
open scoped ENNReal
open CircleTrial (TrialSeed arcRanks rem)

abbrev CutInput := Agent 2 × Span × ℝ × ℝ × TrialSeed
abbrev FragmentInput := Span × ℝ × TrialSeed × (Slot → Point)
abbrev EvalInput := Agent 2 × (Slot → Span)

private theorem measurable_rem_joint : Measurable (fun z : ℝ × ℝ => rem z.1 z.2) := by
  have h := (measurable_of_countable (fun j : ℤ => (j : ℝ))).comp
    ((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).div measurable_snd).floor
  exact measurable_fst.sub (h.mul measurable_snd)

private theorem measurable_rank_input (i : Slot) :
    Measurable (fun z : ℝ × TrialSeed => lifts z.1 z.2 i) := by
  classical
  let X := ℝ × TrialSeed
  let b (i : Slot) (z : X) := (z.2 i).val
  have h (i : Slot) : Measurable (b i) :=
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)
  let t (z : X) := rem (b 1 z) z.1
  let d (z : X) := rem (b 2 z) (1 - z.1)
  have ht : Measurable t := measurable_rem_joint.comp ((h 1).prodMk measurable_fst)
  have hd : Measurable d := measurable_rem_joint.comp
    ((h 2).prodMk (measurable_const.sub measurable_fst))
  have hc : MeasurableSet {z : X | b 3 z < 1 / 2} := measurableSet_lt (h 3) measurable_const
  have hm (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun z => if b 3 z < 1 / 2 then f z else g z) :=
    hf.ite hc hg
  have hsum := (h 0).add (measurable_fst : Measurable (Prod.fst : X → ℝ))
  fin_cases i
  · convert hm _ _ (h 0) (h 0) using 1
    funext z
    unfold lifts
    split <;> rfl
  · convert hm _ _ hsum ((h 0).add ht) using 1
    funext z
    unfold lifts
    split <;> rfl
  · convert hm _ _ hsum (((h 0).add ht).add hd) using 1
    funext z
    unfold lifts
    split <;> rfl
  · convert hm _ _ hsum (((h 0).add hd).add measurable_fst) using 1
    funext z
    unfold lifts
    split <;> rfl

theorem measurable_ranks (i : Slot) :
    Measurable (fun z : ℝ × TrialSeed => ranks z.1 z.2 i) := by
  have h := measurable_rank_input i
  exact Measurable.ite (measurableSet_lt h measurable_const) h (h.sub_const 1)

private theorem measurable_firstSlot (i : Slot) :
    Measurable (fun r : Slot → ℝ => firstSlot r i) := by
  have h (j : Slot) : MeasurableSet {r : Slot → ℝ | r j = r i} :=
    measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)
  exact Measurable.ite (h 0) measurable_const
    (Measurable.ite (h 1) measurable_const (Measurable.ite (h 2) measurable_const measurable_const))

private theorem measurable_lookup {A : Type*} [MeasurableSpace A] :
    Measurable (fun z : (Slot → A) × Slot => z.1 z.2) :=
  measurable_from_prod_countable_left fun i => measurable_pi_apply i

private theorem measurable_cutRequest (i : Slot) :
    Measurable (fun z : CutInput => cutRequest z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 i) := by
  let r (z : CutInput) := ranks z.2.2.2.1 z.2.2.2.2
  have hr : Measurable r :=
    Measurable.of_eval fun j => (measurable_ranks j).comp measurable_snd.snd.snd
  have hi := (measurable_pi_apply i).comp hr
  have hfirst := (measurable_firstSlot i).comp hr
  have htest : MeasurableSet {z : CutInput | r z i = 0 ∨ firstSlot (r z) i ≠ i} :=
    (measurableSet_eq_fun hi measurable_const).union
      (measurableSet_eq_fun hfirst measurable_const).compl
  exact Measurable.ite htest measurable_const (measurable_inl.comp
    (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk (hi.mul measurable_snd.snd.fst))))

theorem measurable_endpoint (i : Slot) :
    Measurable (fun z : FragmentInput => endpoint z.1 z.2.1 z.2.2.1 z.2.2.2 i) := by
  let r (z : FragmentInput) := ranks z.2.1 z.2.2.1
  have hr : Measurable r := Measurable.of_eval fun j => (measurable_ranks j).comp
    (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  have hi := (measurable_pi_apply i).comp hr
  have hfirst := (measurable_firstSlot i).comp hr
  exact Measurable.ite (measurableSet_eq_fun hi measurable_const) measurable_fst.fst
    (measurable_lookup.comp (measurable_snd.snd.snd.prodMk hfirst))

private theorem measurable_parts (i j : Slot) :
    Measurable (fun z : FragmentInput =>
      arcParts z.1 (lifts z.2.1 z.2.2.1 i) (lifts z.2.1 z.2.2.1 j)
        (endpoint z.1 z.2.1 z.2.2.1 z.2.2.2 i) (endpoint z.1 z.2.1 z.2.2.1 z.2.2.2 j)) := by
  have hin : Measurable (fun z : FragmentInput => (z.2.1, z.2.2.1)) :=
    measurable_snd.fst.prodMk measurable_snd.snd.fst
  have hi := (measurable_rank_input i).comp hin
  have hj := (measurable_rank_input j).comp hin
  exact Measurable.ite
    ((measurableSet_lt hi measurable_const).inter (measurableSet_le measurable_const hj))
    (((measurable_endpoint i).prodMk measurable_fst.snd).prodMk
      (measurable_fst.fst.prodMk (measurable_endpoint j)))
    (((measurable_endpoint i).prodMk (measurable_endpoint j)).prodMk
      (measurable_fst.fst.prodMk measurable_fst.fst))

theorem measurable_fragments :
    Measurable (fun z : FragmentInput => fragments z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact (measurable_parts 0 1).fst
  · exact (measurable_parts 0 1).snd
  · exact (measurable_parts 2 3).fst
  · exact (measurable_parts 2 3).snd

/-- A same-point evaluation fills an inactive cut slot. The policy sees it. -/
def cutAction (z : CutInput) (i : Slot) : Query 2 :=
  (cutRequest z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 i).elim Sum.inr
    (fun _ => .inl (z.1, z.2.1.1, z.2.1.1))

/-- A same-point evaluation fills an empty fragment slot. -/
def evalAction (z : EvalInput) (i : Slot) : EvalQuery 2 :=
  let F := z.2 i
  if F.1 < F.2 then (z.1, F) else (z.1, F.1, F.1)

theorem measurable_cutAction (i : Slot) : Measurable (fun z : CutInput => cutAction z i) := by
  let l (z : CutInput × CutQuery 2) : Query 2 := .inr z.2
  let r (z : CutInput × Unit) : Query 2 := .inl (z.1.1, z.1.2.1.1, z.1.2.1.1)
  have hl : Measurable l := measurable_inr.comp measurable_snd
  have hr : Measurable r := measurable_inl.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.fst.fst.prodMk measurable_fst.snd.fst.fst))
  have he := ((hl.sumElim hr).comp (MeasurableEquiv.prodSumDistrib _ _ _).measurable).comp
    (measurable_id.prodMk (measurable_cutRequest i))
  convert he using 1
  funext z
  unfold cutAction
  cases h : cutRequest z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 i <;>
    simp only [Function.comp_apply, id_eq, h] <;> rfl

theorem measurable_evalAction (i : Slot) : Measurable (fun z : EvalInput => evalAction z i) := by
  have hF : Measurable (fun z : EvalInput => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact Measurable.ite (measurableSet_lt hF.fst hF.snd)
    (measurable_fst.prodMk hF) (measurable_fst.prodMk (hF.fst.prodMk hF.fst))

theorem cutAction_legal (profile : Profile 2) (i : Slot) (z : CutInput)
    (hm : z.2.2.1 = (profile z.1).eval z.2.1.1 z.2.1.2)
    (hpos : 0 < z.2.2.1) (hα : z.2.2.2.1 ∈ Icc (1 / 4) (1 / 2)) :
    match cutAction z i with
    | .inl q => q.2.1 ≤ q.2.2
    | .inr q => q.Feasible profile := by
  unfold cutAction
  rcases he : cutRequest z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 i with q | a
  · rw [hm] at hpos he
    exact cutRequest_feasible profile z.1 z.2.1 hα z.2.2.2.2 hpos he
  · exact le_rfl

theorem evalAction_legal (z : EvalInput) (i : Slot) :
    (evalAction z i).2.1 ≤ (evalAction z i).2.2 := by
  dsimp only [evalAction]
  split
  · exact le_of_lt (by assumption)
  · exact le_rfl

def cutStep (profile : Profile 2) (policy : CutPolicy 2) (z : CutInput)
    (i : Slot) (s : (Slot → Point) × QueryHistory 2) : (Slot → Point) × QueryHistory 2 :=
  match cutAction z i with
  | .inl q => (s.1, s.2.push (.inl (q, (profile q.1).eval q.2.1 q.2.2)))
  | .inr q =>
    let y := policy.reply (s.2, q)
    (Function.update s.1 i y, s.2.push (.inr (q, y)))

def cutSteps (profile : Profile 2) (policy : CutPolicy 2) (z : CutInput)
    (start : QueryHistory 2) : ℕ → (Slot → Point) × QueryHistory 2
  | 0 => (fun _ => z.2.1.1, start)
  | k + 1 =>
    if hk : k < 4 then cutStep profile policy z ⟨k, hk⟩ (cutSteps profile policy z start k)
    else cutSteps profile policy z start k

private theorem cutSteps_length (profile : Profile 2) (policy : CutPolicy 2)
    (z : CutInput) (start : QueryHistory 2) (k : ℕ) (hk : k ≤ 4) :
    (cutSteps profile policy z start k).2.1 = start.1 + k := by
  induction k with
  | zero => simp [cutSteps]
  | succ k ih =>
    have hh : k < 4 := by omega
    have ih' := ih hh.le
    rw [cutSteps, dite_eq_left hh]
    unfold cutStep
    cases cutAction z ⟨k, hh⟩ <;> simp [QueryHistory.push, ih', Nat.add_assoc]

private theorem cutSteps_legal (profile : Profile 2) (policy : CutPolicy 2)
    (hp : policy.Legal profile) (z : CutInput) (start : QueryHistory 2)
    (hm : z.2.2.1 = (profile z.1).eval z.2.1.1 z.2.1.2)
    (hpos : 0 < z.2.2.1) (hα : z.2.2.2.1 ∈ Icc (1 / 4) (1 / 2)) :
    ∀ k (i : Slot) q, i.val < k → k ≤ 4 →
      cutRequest z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 i = .inl q →
      q.Answers profile ((cutSteps profile policy z start k).1 i) := by
  intro k
  induction k with
  | zero => intro i q hi; omega
  | succ k ih =>
    intro i q hi hk hq
    have hlt : k < 4 := by omega
    rw [cutSteps, dite_eq_left hlt]
    let j : Slot := ⟨k, hlt⟩
    change q.Answers profile ((cutStep profile policy z j (cutSteps profile policy z start k)).1 i)
    by_cases he : i = j
    · subst i
      have ha : cutAction z j = .inr q := by simp [cutAction, hq]
      simp only [cutStep, ha, Function.update_self]
      exact hp _ _ (by simpa [ha] using cutAction_legal profile j z hm hpos hα)
    · have hi' : i.val < k := by
        by_contra! hn
        exact he (Fin.ext (by dsimp [j]; omega))
      have hr := ih i q hi' hlt.le hq
      unfold cutStep
      cases cutAction z j <;> simpa [Function.update_of_ne he] using hr

def evalValues (profile : Profile 2) (z : EvalInput) : Slot → ℝ :=
  fun i =>
    let q := evalAction z i
    (profile q.1).eval q.2.1 q.2.2

def evalSteps (profile : Profile 2) (z : EvalInput) (start : QueryHistory 2) :
    ℕ → QueryHistory 2
  | 0 => start
  | k + 1 =>
    if hk : k < 4 then
      (evalSteps profile z start k).push (.inl (evalAction z ⟨k, hk⟩, evalValues profile z ⟨k,hk⟩))
    else evalSteps profile z start k

private theorem evalSteps_length (profile : Profile 2) (z : EvalInput) (start : QueryHistory 2)
    (k : ℕ) (hk : k ≤ 4) : (evalSteps profile z start k).1 = start.1 + k := by
  induction k with
  | zero => simp [evalSteps]
  | succ k ih =>
    have hh : k < 4 := by omega
    simp [evalSteps, hh, ih hh.le, QueryHistory.push, Nat.add_assoc]

abbrev Result := QueryHistory 2 × (Slot → Point) × (Slot → ℝ)

/-- Execute all eight slots from the full incoming query history. Cut rules see
every earlier paid slot, including the evaluations used for padding. -/
def run (profile : Profile 2) (policy : CutPolicy 2) (start : QueryHistory 2)
    (other : Agent 2) (z : CutInput) : Result :=
  let (reply, h) := cutSteps profile policy z start 4
  let F := fragments z.2.1 z.2.2.2.1 z.2.2.2.2 reply
  (evalSteps profile (other, F) h 4, reply, evalValues profile (other, F))

theorem run_length (profile : Profile 2) (policy : CutPolicy 2) (start : QueryHistory 2)
    (other : Agent 2) (z : CutInput) :
    (run profile policy start other z).1.1 = start.1 + 8 := by
  change (evalSteps profile _ (cutSteps profile policy z start 4).2 4).1 = _
  rw [evalSteps_length _ _ _ _ le_rfl, cutSteps_length _ _ _ _ _ le_rfl]

theorem run_replies (profile : Profile 2) (policy : CutPolicy 2) (hp : policy.Legal profile)
    (start : QueryHistory 2) (other : Agent 2) (z : CutInput)
    (hm : z.2.2.1 = (profile z.1).eval z.2.1.1 z.2.1.2)
    (hpos : 0 < z.2.2.1) (hα : z.2.2.2.1 ∈ Icc (1 / 4) (1 / 2)) :
    LegalReplies profile z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
      (run profile policy start other z).2.1 := by
  intro i q hq
  exact cutSteps_legal profile policy hp z start hm hpos hα 4 i q i.isLt le_rfl hq

theorem run_observations (profile : Profile 2) (policy : CutPolicy 2) (start : QueryHistory 2)
    (other : Agent 2) (z : CutInput) :
    let out := run profile policy start other z
    Observations profile other (fragments z.2.1 z.2.2.2.1 z.2.2.2.2 out.2.1) out.2.2 := by
  let F := fragments z.2.1 z.2.2.2.1 z.2.2.2.2 (run profile policy start other z).2.1
  change Observations profile other F (evalValues profile (other, F))
  intro i q hq
  by_cases hlt : (F i).1 < (F i).2
  · have hh : (other, F i) = q := by simpa [evalRequest, hlt] using hq
    subst q
    simp [evalValues, evalAction, hlt]
  · simp [evalRequest, hlt] at hq

private theorem measurable_update {A : Type*} [MeasurableSpace A] (i : Slot) :
    Measurable (fun z : (Slot → A) × A => Function.update z.1 i z.2) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Function.update_self] using
      (measurable_snd : Measurable (Prod.snd : (Slot → A) × A → A))
  · simpa only [Function.update_of_ne hj, Function.comp_def] using (measurable_pi_apply j).comp
      (measurable_fst : Measurable (Prod.fst : (Slot → A) × A → Slot → A))

private theorem measurable_cutStep (profile : Profile 2) (policy : CutPolicy 2) (i : Slot) :
    Measurable (fun w : CutInput × ((Slot → Point) × QueryHistory 2) =>
      cutStep profile policy w.1 i w.2) := by
  let S := (Slot → Point) × QueryHistory 2
  let f (z : S × Query 2) : S := match z.2 with
    | .inl q => (z.1.1, z.1.2.push (.inl (q, (profile q.1).eval q.2.1 q.2.2)))
    | .inr q =>
      let y := policy.reply (z.1.2, q)
      (Function.update z.1.1 i y, z.1.2.push (.inr (q, y)))
  have hf : Measurable f := by
    have hpush : Measurable (fun z : QueryHistory 2 × QueryEvent 2 => z.1.push z.2) :=
      Replay.measurable_historyPush
    apply Replay.measurable_prod_sum
    · have he := measurable_snd.prodMk ((Replay.measurable_eval profile).comp
        (measurable_snd : Measurable (Prod.snd : S × EvalQuery 2 → EvalQuery 2)))
      exact measurable_fst.fst.prodMk (hpush.comp
        (measurable_fst.snd.prodMk (measurable_inl.comp he)))
    · have hy := policy.measurable_reply.comp (measurable_fst.snd.prodMk
        (measurable_snd : Measurable (Prod.snd : S × CutQuery 2 → CutQuery 2)))
      exact ((measurable_update i).comp (measurable_fst.fst.prodMk hy)).prodMk
        (hpush.comp (measurable_fst.snd.prodMk
          (measurable_inr.comp (measurable_snd.prodMk hy))))
  exact hf.comp (measurable_snd.prodMk ((measurable_cutAction i).comp measurable_fst))

private theorem measurable_cutSteps (profile : Profile 2) (policy : CutPolicy 2) (k : ℕ) :
    Measurable (fun w : CutInput × QueryHistory 2 =>
      cutSteps profile policy w.1 w.2 k) := by
  induction k with
  | zero => exact (Measurable.of_eval fun _ => measurable_fst.snd.fst.fst).prodMk measurable_snd
  | succ k ih =>
    by_cases hk : k < 4
    · simpa only [cutSteps, dite_eq_left hk, Function.comp_def] using
        (measurable_cutStep profile policy ⟨k, hk⟩).comp (measurable_fst.prodMk ih)
    · simpa only [cutSteps, dite_eq_right hk] using ih

private theorem measurable_evalValues (profile : Profile 2) :
    Measurable (evalValues profile) :=
  Measurable.of_eval fun i => (Replay.measurable_eval profile).comp (measurable_evalAction i)

private theorem measurable_evalSteps (profile : Profile 2) (k : ℕ) :
    Measurable (fun w : EvalInput × QueryHistory 2 => evalSteps profile w.1 w.2 k) := by
  induction k with
  | zero => exact measurable_snd
  | succ k ih =>
    by_cases hk : k < 4
    · let i : Slot := ⟨k, hk⟩
      have hp : Measurable (fun z : QueryHistory 2 × QueryEvent 2 => z.1.push z.2) :=
        Replay.measurable_historyPush
      have ha := (measurable_evalAction i).comp
        (measurable_fst : Measurable (Prod.fst : EvalInput × QueryHistory 2 → EvalInput))
      have hv : Measurable (fun w : EvalInput × QueryHistory 2 => evalValues profile w.1 i) :=
        (measurable_pi_apply i).comp ((measurable_evalValues profile).comp measurable_fst)
      simpa only [evalSteps, dite_eq_left hk, Function.comp_def] using
        hp.comp (ih.prodMk (measurable_inl.comp (ha.prodMk hv)))
    · simpa only [evalSteps, dite_eq_right hk] using ih

theorem measurable_run (profile : Profile 2) (policy : CutPolicy 2) :
    Measurable (fun w : QueryHistory 2 × Agent 2 × CutInput => run profile policy w.1 w.2.1 w.2.2) := by
  let X := QueryHistory 2 × Agent 2 × CutInput
  let steps (w : X) := cutSteps profile policy w.2.2 w.1 4
  have hp : Measurable steps := (measurable_cutSteps profile policy 4).comp
    (measurable_snd.snd.prodMk measurable_fst)
  let data (w : X) : EvalInput :=
    (w.2.1, fragments w.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2 (steps w).1)
  have hd : Measurable data := measurable_snd.fst.prodMk (measurable_fragments.comp
    (measurable_snd.snd.snd.fst.prodMk
      (measurable_snd.snd.snd.snd.snd.fst.prodMk (measurable_snd.snd.snd.snd.snd.snd.prodMk hp.fst))))
  exact ((measurable_evalSteps profile 4).comp (hd.prodMk hp.snd)).prodMk
    (hp.fst.prodMk ((measurable_evalValues profile).comp hd))

theorem measurableSet_accept (α mass : ℝ) :
    MeasurableSet {w : (Slot → Span) × (Slot → ℝ) | accept α mass w.1 w.2} := by
  have h (i : Slot) :
      Measurable (fun w : (Slot → Span) × (Slot → ℝ) =>
        if (w.1 i).1 < (w.1 i).2 then w.2 i else 0) := by
    have hF := (measurable_pi_apply (X := fun _ : Slot => Span) i).comp
      (measurable_fst : Measurable (Prod.fst : (Slot → Span) × (Slot → ℝ) → _))
    exact Measurable.ite (measurableSet_lt hF.fst hF.snd)
      ((measurable_pi_apply i).comp measurable_snd) measurable_const
  exact measurableSet_le (Finset.measurable_sum _ fun i _ => h i) measurable_const

/-- The padded execution inherits its success lower bound uniformly over the
entire incoming query history, for every measurable legal cut rule. -/
theorem run_success (profile : Profile 2) (policy : CutPolicy 2) (hp : policy.Legal profile)
    (start : QueryHistory 2) (smaller other : Agent 2) (I : Span) (hI : I.1 ≤ I.2) (α : ℝ)
    (hα : α ∈ Icc (1 / 4) (1 / 2)) (hs : 0 < (profile smaller).eval I.1 I.2)
    (ho : 0 < (profile other).eval I.1 I.2) :
    let result (u : TrialSeed) :=
      run profile policy start other (smaller, I, (profile smaller).eval I.1 I.2, α, u)
    (1 / 1152 : ℝ≥0∞) ≤ CircleTrial.trialLaw {u |
      accept α ((profile other).eval I.1 I.2) (fragments I α u (result u).2.1) (result u).2.2} := by
  dsimp only
  exact success_for_arbitrary_replies profile smaller other I hI hα hs ho _ _
    (fun r => run_replies profile policy hp start other
      (smaller, I, (profile smaller).eval I.1 I.2, α, r) rfl hs hα)
    (fun r => run_observations profile policy start other
      (smaller, I, (profile smaller).eval I.1 I.2, α, r))

end FairDivision.Cake.WeightedTwoTrial
