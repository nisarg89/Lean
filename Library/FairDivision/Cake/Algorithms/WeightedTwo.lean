import FairDivision.Cake.Geometry.DivisionGeometry
import FairDivision.Cake.Geometry.MeasureIntervals
import FairDivision.Cake.Geometry.RankFibers
import FairDivision.Cake.Algorithms.WeightedTwoTrial
import FairDivision.Cake.Algorithms.WeightedTwoRetry
import FairDivision.Cake.Algorithms.WeightedTwoRender
import FairDivision.Cake.Protocol.Calls
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find

/-! # The weighted two-claimant splitter -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.WeightedTwo

open DivisionGeometry

open MeasureTheory Set
open scoped ENNReal

/-- The fraction of the smaller initial entitlement determines the query bound. -/
def splitFactor (lam : ℝ) : ℝ := 1 + Real.log (1 / min lam (1 - lam))

/-- After the first crossing of one quarter, doubling leaves the fraction at most one half. -/
theorem bisectionAccounting (α : ℝ) (hα : 0 < α ∧ α ≤ 1 / 2) :
    ∃ k : ℕ, (∀ j < k, (2 : ℝ)^j * α < 1 / 4) ∧
      (2 : ℝ)^k * α ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧
      (k : ℝ) * Real.log 2 ≤ Real.log (1 / α) := by
  have hex : ∃ k : ℕ, 1 / 4 ≤ (2 : ℝ)^k * α := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (4 * α)) (show (1 : ℝ) < 2 by norm_num)
    refine ⟨k, ?_⟩
    have h := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hα.1)).mp hk
    nlinarith
  let k := Nat.find hex
  have hmin (j : ℕ) (hj : j < k) : (2 : ℝ)^j * α < 1 / 4 :=
    lt_of_not_ge (Nat.find_min hex hj)
  have hk : (2 : ℝ)^k * α ≤ 1 / 2 := by
    cases hk : k with
    | zero => simpa only [pow_zero, one_mul] using hα.2
    | succ j =>
      have hj := hmin j (by omega)
      rw [pow_succ]
      linarith
  refine ⟨k, hmin, ⟨Nat.find_spec hex, hk⟩, ?_⟩
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) ((le_div_iff₀ hα.1).2 (hk.trans (by norm_num)))

/-- The live span, its two observed masses, and the live claim of the smaller agent. -/
abbrev BisectState := (Point × Point) × ℝ × ℝ × ℝ

def BisectState.span (s : BisectState) : Point × Point := s.1
def BisectState.smallMass (s : BisectState) : ℝ := s.2.1
def BisectState.largeMass (s : BisectState) : ℝ := s.2.2.1
def BisectState.fraction (s : BisectState) : ℝ := s.2.2.2

def halve (i : Agent 2) (s : BisectState) : CutQuery 2 :=
  (i, s.span.1, s.smallMass / 2)

def inspect (j : Agent 2) (s : BisectState) (y : Point) : EvalQuery 2 :=
  (j, s.span.1, y)

/-- Keep the cheaper half and infer its large-agent mass using the cached total. -/
def keep (s : BisectState) (y : Point) (leftMass : ℝ) : BisectState :=
  if leftMass ≤ s.largeMass / 2 then
    ((s.span.1, y), s.smallMass / 2, leftMass, 2 * s.fraction)
  else ((y, s.span.2), s.smallMass / 2, s.largeMass - leftMass, 2 * s.fraction)

theorem measurable_keep : Measurable (fun z : BisectState × Point × ℝ => keep z.1 z.2.1 z.2.2) := by
  apply Measurable.ite
    (measurableSet_le measurable_snd.snd
      ((measurable_fst.snd.snd.fst : Measurable (fun z : BisectState × Point × ℝ =>
        z.1.largeMass)).div_const 2))
  · exact (measurable_fst.fst.fst.prodMk measurable_snd.fst).prodMk
      ((measurable_fst.snd.fst.div_const 2).prodMk
        (measurable_snd.snd.prodMk (measurable_fst.snd.snd.snd.const_mul 2)))
  · exact (measurable_snd.fst.prodMk measurable_fst.fst.snd).prodMk
      ((measurable_fst.snd.fst.div_const 2).prodMk
        ((measurable_fst.snd.snd.fst.sub measurable_snd.snd).prodMk
          (measurable_fst.snd.snd.snd.const_mul 2)))

def Valid (profile : Profile 2) (small large : Agent 2) (s : BisectState) : Prop :=
  s.span.1 < s.span.2 ∧ 0 < s.smallMass ∧ 0 < s.fraction ∧ s.fraction ≤ 1 / 2 ∧
    s.smallMass = (profile small).eval s.span.1 s.span.2 ∧
    s.largeMass = (profile large).eval s.span.1 s.span.2

theorem halve_feasible {profile : Profile 2} {small large : Agent 2} {s : BisectState}
    (hs : Valid profile small large s) : (halve small s).Feasible profile := by
  obtain ⟨_, hpos, _, _, hmass, _⟩ := hs
  exact ⟨by change 0 ≤ s.smallMass / 2; positivity, by
    change s.smallMass / 2 ≤ (profile small).eval s.span.1 1
    calc
      s.smallMass / 2 ≤ s.smallMass := by linarith
      _ = _ := hmass
      _ ≤ _ := (profile small).monotone_eval_right s.span.1 le_top⟩

/-- Every legal median cut works, including replies from a plateau. The smaller
agent's absolute target is invariant while the larger agent's weakly decreases. -/
theorem keep_spec {profile : Profile 2} {small large : Agent 2} {s : BisectState}
    (hs : Valid profile small large s) (hα : s.fraction < 1 / 4) {y : Point}
    (hy : (halve small s).Answers profile y) :
    let leftMass := (profile large).eval s.span.1 y
    let t := keep s y leftMass
    s.span.1 < y ∧ y < s.span.2 ∧ Valid profile small large t ∧
      s.span.1 ≤ t.span.1 ∧ t.span.2 ≤ s.span.2 ∧
      (t.span.1 = s.span.1 ∨ t.span.1 = y) ∧
      (t.span.2 = s.span.2 ∨ t.span.2 = y) ∧
      t.fraction = 2 * s.fraction ∧
      t.fraction * t.smallMass = s.fraction * s.smallMass ∧
      t.fraction * t.largeMass ≤ s.fraction * s.largeMass := by
  obtain ⟨_, hm, hp, _, hM, hN⟩ := hs
  have hy' := RankFibers.strictPrefixCut_local profile small
    (show 0 < s.smallMass / 2 by linarith)
    (show s.smallMass / 2 < (profile small).eval s.span.1 s.span.2 by rw [← hM]; linarith) hy
  have hleft : (profile small).eval s.span.1 y = s.smallMass / 2 := hy.2
  have hsmall := (profile small).eval_add hy'.1.le hy'.2.le
  have hlarge := (profile large).eval_add hy'.1.le hy'.2.le
  have hright : (profile small).eval y s.span.2 = s.smallMass / 2 := by linarith
  dsimp only
  refine ⟨hy'.1, hy'.2, ?_⟩
  unfold keep
  split
  · rename_i h
    refine ⟨⟨hy'.1, by change 0 < s.smallMass / 2; linarith,
      by change 0 < 2 * s.fraction; linarith,
      by change 2 * s.fraction ≤ 1 / 2; linarith, hleft.symm, rfl⟩, le_rfl, hy'.2.le,
      Or.inl rfl, Or.inr rfl, rfl, ?_, ?_⟩
    · change 2 * s.fraction * (s.smallMass / 2) = s.fraction * s.smallMass
      ring
    · change 2 * s.fraction * (profile large).eval s.span.1 y ≤ s.fraction * s.largeMass
      have hb := mul_le_mul_of_nonneg_left
        (show 2 * (profile large).eval s.span.1 y ≤ s.largeMass from by linarith) hp.le
      linarith only [hb]
  · rename_i h
    refine ⟨⟨hy'.2, by change 0 < s.smallMass / 2; linarith,
      by change 0 < 2 * s.fraction; linarith,
      by change 2 * s.fraction ≤ 1 / 2; linarith, hright.symm, ?_⟩, hy'.1.le, le_rfl,
      Or.inr rfl, Or.inl rfl, rfl, ?_, ?_⟩
    · change s.largeMass - (profile large).eval s.span.1 y = (profile large).eval y s.span.2
      linarith
    · change 2 * s.fraction * (s.smallMass / 2) = s.fraction * s.smallMass
      ring
    · change 2 * s.fraction * (s.largeMass - (profile large).eval s.span.1 y) ≤
        s.fraction * s.largeMass
      have hb := mul_le_mul_of_nonneg_left
        (show 2 * (s.largeMass - (profile large).eval s.span.1 y) ≤ s.largeMass from by linarith) hp.le
      linarith only [hb]

/-- A positive smaller-agent target in a zero-large-mass span can be cut directly. -/
def finalCut (small : Agent 2) (s : BisectState) : CutQuery 2 :=
  (small, s.span.1, s.fraction * s.smallMass)

theorem finalCut_spec {profile : Profile 2} {small large : Agent 2} {s : BisectState}
    (hs : Valid profile small large s) (hz : s.largeMass = 0) :
    (finalCut small s).Feasible profile ∧
      ∀ y, (finalCut small s).Answers profile y →
        s.span.1 < y ∧ y < s.span.2 ∧
        (profile small).eval s.span.1 y = s.fraction * s.smallMass ∧
        (profile large).eval s.span.1 y = 0 := by
  obtain ⟨_, hm, hp, hhalf, hM, hN⟩ := hs
  have hpos := mul_pos hp hm
  have hlt : s.fraction * s.smallMass < (profile small).eval s.span.1 s.span.2 := by
    rw [← hM]
    exact mul_lt_of_lt_one_left hm (by linarith)
  refine ⟨⟨hpos.le, hlt.le.trans ((profile small).monotone_eval_right s.span.1 le_top)⟩, ?_⟩
  intro y hy
  have hi := RankFibers.strictPrefixCut_local profile small hpos hlt hy
  exact ⟨hi.1, hi.2, hy.2, le_antisymm
    (((profile large).monotone_eval_right s.span.1 hi.2.le).trans (hN ▸ hz).le)
    measureReal_nonneg⟩

open CircleTrial (TrialSeed)

/-- One retry either accepts its measured offer or continues with the complete
paid transcript, including any inactive-slot evaluation. -/
def attempt (profile : Profile 2) (policy : CutPolicy 2) (small large : Agent 2)
    (s : BisectState) (w : QueryHistory 2 × TrialSeed) : Unit ⊕ QueryHistory 2 := by
  classical
  let out := WeightedTwoTrial.run profile policy w.1 large
    (small, s.span, s.smallMass, s.fraction, w.2)
  let F := PhysicalArcTrial.fragments s.span s.fraction w.2 out.2.1
  exact if PhysicalArcTrial.accept s.fraction s.largeMass F out.2.2 then .inl () else .inr out.1

private def acceptance (profile : Profile 2) (policy : CutPolicy 2) (small large : Agent 2)
    (s : BisectState) : Set (QueryHistory 2 × TrialSeed) :=
  {w | let out := WeightedTwoTrial.run profile policy w.1 large
          (small, s.span, s.smallMass, s.fraction, w.2)
       PhysicalArcTrial.accept s.fraction s.largeMass
         (PhysicalArcTrial.fragments s.span s.fraction w.2 out.2.1) out.2.2}

set_option maxHeartbeats 4000000 in
-- Joint measurability here elaborates the whole nested trial-input product.
private theorem measurable_observations (profile : Profile 2) (policy : CutPolicy 2)
    (small large : Agent 2) (s : BisectState) :
    Measurable (fun w : QueryHistory 2 × TrialSeed => WeightedTwoTrial.run profile policy w.1 large
      (small, s.span, s.smallMass, s.fraction, w.2)) := by
  let X := QueryHistory 2 × TrialSeed
  have hsmall : Measurable (fun _ : X => small) := measurable_const
  have hlarge : Measurable (fun _ : X => large) := measurable_const
  have hI : Measurable (fun _ : X => s.span) := measurable_const
  have hM : Measurable (fun _ : X => s.smallMass) := measurable_const
  have hα : Measurable (fun _ : X => s.fraction) := measurable_const
  have hseed : Measurable (Prod.snd : X → TrialSeed) := measurable_snd
  have hin : Measurable (fun w : X =>
      (w.1, large, small, s.span, s.smallMass, s.fraction, w.2)) :=
    measurable_fst.prodMk (hlarge.prodMk
      (hsmall.prodMk (hI.prodMk (hM.prodMk (hα.prodMk hseed)))))
  let Y := QueryHistory 2 × Agent 2 × WeightedTwoTrial.CutInput
  have hrun : Measurable (fun w : Y => WeightedTwoTrial.run profile policy w.1 w.2.1 w.2.2) :=
    WeightedTwoTrial.measurable_run profile policy
  simpa only [Function.comp_def] using hrun.comp hin

private theorem measurable_acceptance (profile : Profile 2) (policy : CutPolicy 2)
    (small large : Agent 2) (s : BisectState) :
    MeasurableSet (acceptance profile policy small large s) := by
  let out (w : QueryHistory 2 × TrialSeed) := WeightedTwoTrial.run profile policy w.1 large
    (small, s.span, s.smallMass, s.fraction, w.2)
  have hout : Measurable out := measurable_observations profile policy small large s
  have hF : Measurable (fun w : QueryHistory 2 × TrialSeed =>
      PhysicalArcTrial.fragments s.span s.fraction w.2 (out w).2.1) :=
    WeightedTwoTrial.measurable_fragments.comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_snd.prodMk hout.snd.fst)))
  exact (hF.prodMk hout.snd.snd)
    (WeightedTwoTrial.measurableSet_accept s.fraction s.largeMass)

theorem measurable_attempt (profile : Profile 2) (policy : CutPolicy 2) (small large : Agent 2)
    (s : BisectState) : Measurable (attempt profile policy small large s) := by
  classical
  let out (w : QueryHistory 2 × TrialSeed) := WeightedTwoTrial.run profile policy w.1 large
    (small, s.span, s.smallMass, s.fraction, w.2)
  have hout : Measurable out := measurable_observations profile policy small large s
  exact Measurable.ite (measurable_acceptance profile policy small large s) measurable_const
    (measurable_inr.comp hout.fst)

private theorem attempt_failure {profile : Profile 2} {policy : CutPolicy 2}
    (hp : policy.Legal profile) {small large : Agent 2} {s : BisectState}
    (hs : Valid profile small large s) (hLarge : 0 < s.largeMass)
    (hfrac : 1 / 4 ≤ s.fraction) (start : QueryHistory 2) :
    CircleTrial.trialLaw {u | attempt profile policy small large s (start, u) ∈
      WeightedTwoRetry.active} ≤ 1 - (1 / 1152 : ℝ≥0∞) := by
  classical
  have hProb : IsProbabilityMeasure CircleTrial.trialLaw := by
    unfold CircleTrial.trialLaw
    infer_instance
  let E := Prod.mk start ⁻¹' acceptance profile policy small large s
  have hE : MeasurableSet E :=
    (measurable_const.prodMk measurable_id) (measurable_acceptance profile policy small large s)
  have hcomp : {u | attempt profile policy small large s (start, u) ∈
      WeightedTwoRetry.active} = Eᶜ := by
    ext u
    change (if (start, u) ∈ acceptance profile policy small large s then Sum.inl ()
      else Sum.inr (WeightedTwoTrial.run profile policy start large
        (small, s.span, s.smallMass, s.fraction, u)).1) ∈ WeightedTwoRetry.active ↔
      (start, u) ∉ acceptance profile policy small large s
    split <;> simp_all [WeightedTwoRetry.active]
  have hlo : (1 / 1152 : ℝ≥0∞) ≤ CircleTrial.trialLaw E := by
    obtain ⟨hab, hsmall, _, hupper, hM, hN⟩ := hs
    unfold E acceptance
    simp only [preimage_ofPred_eq, hM, hN]
    exact WeightedTwoTrial.run_success profile policy hp start small large s.span hab.le
      s.fraction ⟨hfrac, hupper⟩ (hM ▸ hsmall) (hN ▸ hLarge)
  rw [hcomp, measure_compl hE (measure_ne_top _ _), measure_univ]
  exact tsub_le_tsub_left hlo _

theorem retries_spec {profile : Profile 2} {policy : CutPolicy 2}
    (hp : policy.Legal profile) {small large : Agent 2} {s : BisectState}
    (hs : Valid profile small large s) (hLarge : 0 < s.largeMass) (hfrac : 1 / 4 ≤ s.fraction)
    (start : QueryHistory 2) :
    let trial := attempt profile policy small large s
    (∀ᵐ seed ∂seedLaw, ∃ k, WeightedTwoRetry.replay trial start seed k = Sum.inl ()) ∧
      (∫⁻ seed, ∑' k, (WeightedTwoRetry.reaches trial start k).indicator
        (fun _ => (8 : ℝ≥0∞)) seed ∂seedLaw) ≤ 9216 := by
  let trial := attempt profile policy small large s
  have hmeas : Measurable trial := measurable_attempt profile policy small large s
  have hfail := attempt_failure hp hs hLarge hfrac
  refine ⟨WeightedTwoRetry.ae_stop trial hmeas start (1 / 1152) (by norm_num) hfail, ?_⟩
  calc
    (∫⁻ seed, ∑' k, (WeightedTwoRetry.reaches trial start k).indicator
        (fun _ => (8 : ℝ≥0∞)) seed ∂seedLaw) ≤ 8 / (1 / 1152) :=
      WeightedTwoRetry.expected_charge_le trial hmeas start (1 / 1152) 8 (by norm_num) hfail
    _ = 9216 := by
      rw [one_div, div_eq_mul_inv, inv_inv]
      norm_num

namespace Controller

open PhysicalArcTrial (Slot fragments accept)

abbrev Context := Interval × Agent 2 × Agent 2
abbrev Registers := Point × TrialSeed × TrialSeed × (Slot → ℝ)
abbrev Frame := Context × BisectState × Registers
abbrev State := ℕ × Frame
private abbrev Input := Frame × Event 2

private def small (f : Frame) : Agent 2 := f.1.2.1
private def large (f : Frame) : Agent 2 := f.1.2.2
private def bisect (f : Frame) : BisectState := f.2.1
private def mark (f : Frame) : Point := f.2.2.1
private def tape (f : Frame) : TrialSeed := f.2.2.2.1
private def replies (f : Frame) : Slot → Point := f.2.2.2.2.1
private def masses (f : Frame) : Slot → ℝ := f.2.2.2.2.2

private def requestCut (f : Frame) : WeightedTwoTrial.CutInput :=
  (small f, (bisect f).span, (bisect f).smallMass, (bisect f).fraction, tape f)

private def requestEval (f : Frame) : WeightedTwoTrial.EvalInput :=
  (large f, fragments (bisect f).span (bisect f).fraction (tape f) (replies f))

private theorem measurable_requestCut : Measurable requestCut :=
  measurable_fst.snd.fst.prodMk (measurable_snd.fst.fst.prodMk
    (measurable_snd.fst.snd.fst.prodMk
      (measurable_snd.fst.snd.snd.snd.prodMk measurable_snd.snd.snd.fst)))

private theorem measurable_requestEval : Measurable requestEval :=
  measurable_fst.snd.snd.prodMk (WeightedTwoTrial.measurable_fragments.comp
    (measurable_snd.fst.fst.prodMk (measurable_snd.fst.snd.snd.snd.prodMk
      (measurable_snd.snd.snd.fst.prodMk measurable_snd.snd.snd.snd.fst))))

private def draw : Step 2 := .inr (.inl ())
private def askEval (q : EvalQuery 2) : Step 2 := .inl (.inl q)
private def askCut (q : CutQuery 2) : Step 2 := .inl (.inr q)

def action (render : State → Division 2) (state : State) : Step 2 :=
  let f := state.2
  let s := bisect f
  match state.1 with
  | 0 => askEval (small f, s.span)
  | 1 => askEval (large f, s.span)
  | 2 => askCut (halve (small f) s)
  | 3 => askEval (inspect (large f) s (mark f))
  | 4 => askCut (finalCut (small f) s)
  | k + 5 =>
    if k < 4 then draw
    else if hk : k < 8 then .inl (WeightedTwoTrial.cutAction (requestCut f) ⟨k-4, by omega⟩)
    else if hk : k < 12 then askEval (WeightedTwoTrial.evalAction (requestEval f) ⟨k-8, by omega⟩)
    else .inr (.inr (render state))

theorem measurable_action (render : State → Division 2) (hrender : Measurable render) :
    Measurable (action render) := by
  apply measurable_from_prod_countable_right
  intro status
  have hE : Measurable askEval := measurable_inl.comp measurable_inl
  have hC : Measurable askCut := measurable_inl.comp measurable_inr
  match status with
  | 0 => exact hE.comp (measurable_fst.snd.fst.prodMk measurable_snd.fst.fst)
  | 1 => exact hE.comp (measurable_fst.snd.snd.prodMk measurable_snd.fst.fst)
  | 2 => exact hC.comp (measurable_fst.snd.fst.prodMk (measurable_snd.fst.fst.fst.prodMk
      (measurable_snd.fst.snd.fst.div_const 2)))
  | 3 => exact hE.comp (measurable_fst.snd.snd.prodMk
      (measurable_snd.fst.fst.fst.prodMk measurable_snd.snd.fst))
  | 4 => exact hC.comp (measurable_fst.snd.fst.prodMk (measurable_snd.fst.fst.fst.prodMk
      (measurable_snd.fst.snd.snd.snd.mul measurable_snd.fst.snd.fst)))
  | k + 5 =>
    by_cases h₀ : k < 4
    · simpa only [action, ite_eq_left h₀] using
        (measurable_const : Measurable (fun _ : Frame => draw))
    by_cases h₁ : k < 8
    · simpa only [action, ite_eq_right h₀, dite_eq_left h₁, Function.comp_def] using
        (measurable_inl.comp ((WeightedTwoTrial.measurable_cutAction
          (⟨k-4, by omega⟩ : Slot)).comp measurable_requestCut))
    by_cases h₂ : k < 12
    · simpa only [action, ite_eq_right h₀, dite_eq_right h₁, dite_eq_left h₂,
        Function.comp_def] using hE.comp
          ((WeightedTwoTrial.measurable_evalAction (⟨k-8, by omega⟩ : Slot)).comp
            measurable_requestEval)
    · simpa only [action, ite_eq_right h₀, dite_eq_right h₁, dite_eq_right h₂,
        Function.comp_def] using measurable_inr.comp (measurable_inr.comp
          (hrender.comp (measurable_const.prodMk measurable_id :
            Measurable (fun f : Frame => (k + 5, f)))))

private def evalAnswer : Event 2 → ℝ :=
  Sum.elim Prod.snd (fun _ => 0)

private def cutAnswer : Event 2 → Point :=
  Sum.elim (fun _ => 0) (Sum.elim Prod.snd (fun _ => 0))

private def drawAnswer : Event 2 → Point :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) id)

private theorem measurable_evalAnswer : Measurable evalAnswer :=
  measurable_snd.sumElim measurable_const

private theorem measurable_cutAnswer : Measurable cutAnswer :=
  measurable_const.sumElim (measurable_snd.sumElim measurable_const)

private theorem measurable_drawAnswer : Measurable drawAnswer :=
  measurable_const.sumElim (measurable_const.sumElim measurable_id)

private theorem update_measurable {A : Type*} [MeasurableSpace A] (i : Slot) :
    Measurable (fun z : (Slot → A) × A => Function.update z.1 i z.2) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using
      (measurable_snd : Measurable (Prod.snd : (Slot → A) × A → A))
  · simpa only [Function.update_of_ne h, Function.comp_def] using
      (measurable_pi_apply j).comp
        (measurable_fst : Measurable (Prod.fst : (Slot → A) × A → Slot → A))

private def rememberCut (i : Slot) (v : Slot → Point) (e : Event 2) : Slot → Point :=
  match e with
  | .inr (.inl (_, y)) => Function.update v i y
  | _ => v

private theorem measurable_rememberCut (i : Slot) :
    Measurable (fun w : (Slot → Point) × Event 2 => rememberCut i w.1 w.2) := by
  apply Replay.measurable_prod_sum
  · exact measurable_fst
  · apply Replay.measurable_prod_sum
    · exact (update_measurable i).comp (measurable_fst.prodMk measurable_snd.snd)
    · exact measurable_fst

private def firstReplies (k : ℕ) (f : Frame) : Slot → Point :=
  if k = 3 then fun _ => (bisect f).span.1 else replies f

private theorem measurable_firstReplies (k : ℕ) : Measurable (firstReplies k) := by
  by_cases hk : k = 3
  · have he : firstReplies k = fun f _ => (bisect f).span.1 := by
      funext f
      rw [firstReplies, ite_eq_left hk]
    rw [he]
    exact Measurable.of_eval fun _ => measurable_snd.fst.fst.fst
  · have he : firstReplies k = replies := by
      funext f
      rw [firstReplies, ite_eq_right hk]
    rw [he]
    exact measurable_snd.snd.snd.snd.fst

private def loopPhase (s : BisectState) : ℕ :=
  if s.largeMass ≤ 0 then 4 else if s.fraction < 1 / 4 then 2 else 5

private theorem measurable_loopPhase : Measurable loopPhase := by
  have hN : Measurable BisectState.largeMass := measurable_snd.snd.fst
  have hR : Measurable BisectState.fraction := measurable_snd.snd.snd
  exact Measurable.ite (measurableSet_le hN measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt hR measurable_const) measurable_const measurable_const)

private def measuredPhase (s : BisectState) : ℕ :=
  if s.smallMass ≤ 0 then 20 else if s.largeMass ≤ 0 then 19 else loopPhase s

private theorem measurable_measuredPhase : Measurable measuredPhase := by
  have hM : Measurable BisectState.smallMass := measurable_snd.fst
  have hN : Measurable BisectState.largeMass := measurable_snd.snd.fst
  exact Measurable.ite (measurableSet_le hM measurable_const) measurable_const
    (Measurable.ite (measurableSet_le hN measurable_const) measurable_const measurable_loopPhase)

private def putSmall (w : Input) : BisectState :=
  let s := bisect w.1
  (s.span, evalAnswer w.2, s.largeMass, s.fraction)

private def putLarge (w : Input) : BisectState :=
  let s := bisect w.1
  (s.span, s.smallMass, evalAnswer w.2, s.fraction)

private def assemble (w : Input) : BisectState := keep (bisect w.1) (mark w.1) (evalAnswer w.2)

private theorem measurable_putSmall : Measurable putSmall :=
  measurable_fst.snd.fst.fst.prodMk ((measurable_evalAnswer.comp measurable_snd).prodMk
    measurable_fst.snd.fst.snd.snd)

private theorem measurable_putLarge : Measurable putLarge :=
  measurable_fst.snd.fst.fst.prodMk (measurable_fst.snd.fst.snd.fst.prodMk
    ((measurable_evalAnswer.comp measurable_snd).prodMk measurable_fst.snd.fst.snd.snd.snd))

private theorem measurable_assemble : Measurable assemble :=
  measurable_keep.comp (measurable_fst.snd.fst.prodMk
    (measurable_fst.snd.snd.fst.prodMk (measurable_evalAnswer.comp measurable_snd)))

private theorem measurableSet_finish :
    MeasurableSet {z : Frame × (Slot → ℝ) |
      accept (bisect z.1).fraction (bisect z.1).largeMass (requestEval z.1).2 z.2} := by
  have hF : Measurable (fun z : Frame × (Slot → ℝ) => (requestEval z.1).2) :=
    measurable_requestEval.snd.comp measurable_fst
  have hvals (i : Slot) : Measurable (fun z : Frame × (Slot → ℝ) =>
      if ((requestEval z.1).2 i).1 < ((requestEval z.1).2 i).2 then z.2 i else 0) := by
    have hi := (measurable_pi_apply i).comp hF
    exact Measurable.ite (measurableSet_lt hi.fst hi.snd)
      ((measurable_pi_apply i).comp measurable_snd) measurable_const
  exact measurableSet_le (Finset.measurable_sum _ fun i _ => hvals i)
    (measurable_fst.snd.fst.snd.snd.snd.mul measurable_fst.snd.fst.snd.snd.fst)

private def resultPhase (f : Frame) (v : Slot → ℝ) : ℕ := by
  classical
  exact if accept (bisect f).fraction (bisect f).largeMass (requestEval f).2 v then 17 else 5

def receive (input : State × Event 2) : State := by
  classical
  let f := input.1.2
  let e := input.2
  let w : Input := (f, e)
  exact match input.1.1 with
  | 0 => (1, f.1, putSmall w, f.2.2)
  | 1 => let s := putLarge w; (measuredPhase s, f.1, s, f.2.2)
  | 2 => (3, f.1, bisect f, cutAnswer e, tape f, replies f, masses f)
  | 3 => let s := assemble w; (loopPhase s, f.1, s, f.2.2)
  | 4 => (18, f.1, bisect f, cutAnswer e, tape f, replies f, masses f)
  | k + 5 =>
    if hk : k < 4 then
      (k+6, f.1, bisect f, mark f, Function.update (tape f) ⟨k, hk⟩ (drawAnswer e),
        firstReplies k f, masses f)
    else if hk : k < 8 then
      (k+6, f.1, bisect f, mark f, tape f,
        rememberCut ⟨k-4, by omega⟩ (replies f) e, masses f)
    else if hk : k < 12 then
      let v := Function.update (masses f) ⟨k-8, by omega⟩ (evalAnswer e)
      let j := if k < 11 then k+6 else resultPhase f v
      (j, f.1, bisect f, mark f, tape f, replies f, v)
    else input.1

theorem measurable_receive : Measurable receive := by
  classical
  have h : Measurable (fun p : ℕ × Input => receive ((p.1, p.2.1), p.2.2)) := by
    apply measurable_from_prod_countable_right
    intro status
    have hf : Measurable (Prod.fst : Input → Frame) := measurable_fst
    have hmark : Measurable (fun w : Input => mark w.1) := hf.snd.snd.fst
    have hdraw : Measurable (fun w : Input => tape w.1) := hf.snd.snd.snd.fst
    have hreply : Measurable (fun w : Input => replies w.1) := hf.snd.snd.snd.snd.fst
    have hmass : Measurable (fun w : Input => masses w.1) := hf.snd.snd.snd.snd.snd
    have hc := measurable_cutAnswer.comp (measurable_snd : Measurable (Prod.snd : Input → Event 2))
    have hu := measurable_drawAnswer.comp (measurable_snd : Measurable (Prod.snd : Input → Event 2))
    have hv := measurable_evalAnswer.comp (measurable_snd : Measurable (Prod.snd : Input → Event 2))
    match status with
    | 0 => exact measurable_const.prodMk (hf.fst.prodMk
        (measurable_putSmall.prodMk hf.snd.snd))
    | 1 => exact (measurable_measuredPhase.comp measurable_putLarge).prodMk (hf.fst.prodMk
        (measurable_putLarge.prodMk hf.snd.snd))
    | 2 => exact measurable_const.prodMk (hf.fst.prodMk
        (hf.snd.fst.prodMk (hc.prodMk hf.snd.snd.snd)))
    | 3 => exact (measurable_loopPhase.comp measurable_assemble).prodMk (hf.fst.prodMk
        (measurable_assemble.prodMk hf.snd.snd))
    | 4 => exact measurable_const.prodMk (hf.fst.prodMk
        (hf.snd.fst.prodMk (hc.prodMk hf.snd.snd.snd)))
    | k + 5 =>
      by_cases h₀ : k < 4
      · simpa only [receive, dite_eq_left h₀, Function.comp_def, bisect] using
          measurable_const.prodMk (hf.fst.prodMk (hf.snd.fst.prodMk (hmark.prodMk
            (((update_measurable (⟨k, h₀⟩ : Slot)).comp (hdraw.prodMk hu)).prodMk
              (((measurable_firstReplies k).comp hf).prodMk hmass)))))
      by_cases h₁ : k < 8
      · simpa only [receive, dite_eq_right h₀, dite_eq_left h₁, Function.comp_def, bisect] using
          measurable_const.prodMk (hf.fst.prodMk (hf.snd.fst.prodMk (hmark.prodMk
            (hdraw.prodMk (((measurable_rememberCut (⟨k-4, by omega⟩ : Slot)).comp
              (hreply.prodMk measurable_snd)).prodMk hmass)))))
      by_cases h₂ : k < 12
      · let v (w : Input) := Function.update (masses w.1) (⟨k-8, by omega⟩ : Slot) (evalAnswer w.2)
        have hmv : Measurable v := (update_measurable _).comp (hmass.prodMk hv)
        let tag (w : Input) := if k < 11 then k+6 else resultPhase w.1 (v w)
        have htag : Measurable tag := by
          by_cases he : k < 11
          · simp [tag, he]
          · simp only [tag, ite_eq_right he, resultPhase]
            exact Measurable.ite ((hf.prodMk hmv) measurableSet_finish) measurable_const
              measurable_const
        simpa only [receive, dite_eq_right h₀, dite_eq_right h₁, dite_eq_left h₂,
          Function.comp_def, bisect, tag, v] using htag.prodMk (hf.fst.prodMk (hf.snd.fst.prodMk
            (hmark.prodMk (hdraw.prodMk (hreply.prodMk hmv)))))
      · simpa only [receive, dite_eq_right h₀, dite_eq_right h₁, dite_eq_right h₂] using
          (measurable_const.prodMk hf : Measurable (fun w : Input => (k + 5, w.1)))
  exact h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

theorem controller {render : State → Division 2} (hrender : Measurable render) :
    ∃ advance : State × Event 2 → State, Measurable advance ∧
      ∃ emit : State → Step 2, Measurable emit ∧
        (∀ s : State, 5 ≤ s.1 → s.1 ≤ 8 → emit s = .inr (.inl ())) ∧
        (∀ s : State, s.1 ≤ 4 ∨ (9 ≤ s.1 ∧ s.1 ≤ 16) → ∃ q, emit s = .inl q) ∧
        (∀ s : State, 17 ≤ s.1 → emit s = .inr (.inr (render s))) ∧
        ∀ s : State, 5 ≤ s.1 → s.1 ≤ 8 → ∀ u : Point,
          (advance (s, .inr (.inr u))).1 = s.1 + 1 := by
  refine ⟨receive, measurable_receive, action render, measurable_action render hrender, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, f⟩ h₁ h₂
    change 5 ≤ j at h₁
    change j ≤ 8 at h₂
    interval_cases j <;> rfl
  · rintro ⟨j, f⟩ hj
    rcases hj with hj | ⟨h₁, h₂⟩
    · change j ≤ 4 at hj
      interval_cases j <;> exact ⟨_, rfl⟩
    · change 9 ≤ j at h₁
      change j ≤ 16 at h₂
      interval_cases j <;> exact ⟨_, rfl⟩
  · rintro ⟨j, f⟩ hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 5 := ⟨j-5, by change 17 ≤ j at hj; omega⟩
    have h : ¬ k < 12 := by change 17 ≤ k + 5 at hj; omega
    simp [action, show ¬k < 4 by omega, show ¬k < 8 by omega, h]
  · rintro ⟨j, f⟩ h₁ h₂ u
    change 5 ≤ j at h₁
    change j ≤ 8 at h₂
    interval_cases j <;> rfl

def compile (render : State → Division 2) (hrender : Measurable render) (base : ℕ)
    (entry : State) : Protocol 2 :=
  Calls.compile receive (action render) measurable_receive (measurable_action render hrender) base entry

theorem measurable_compile (render : State → Division 2) (hrender : Measurable render) :
    Measurable (fun z : (ℕ × State) × History 2 =>
      (compile render hrender z.1.1 z.1.2).next z.2) :=
  Calls.measurable_compile receive (action render) measurable_receive (measurable_action render hrender)

abbrev Live := State × History 2 × QueryHistory 2 × ℕ
abbrev Exit := History 2 × Division 2 × ℕ
abbrev Replay := Live ⊕ Exit

def erase : Replay → RunState 2
  | .inl l => .running l.2.1 l.2.2.1 l.2.2.2
  | .inr d => .returned d.1 d.2.1 d.2.2

def evalStep (profile : Profile 2) (l : Live) (q : EvalQuery 2) : Live :=
  let ans := (profile q.1).eval q.2.1 q.2.2
  (receive (l.1, .inl (q, ans)), l.2.1.push (.inl (q, ans)), l.2.2.1.push (.inl (q, ans)), l.2.2.2)

def cutStep (policy : CutPolicy 2) (l : Live) (q : CutQuery 2) : Live :=
  let ans := policy.reply (l.2.2.1, q)
  (receive (l.1, .inr (.inl (q, ans))), l.2.1.push (.inr (.inl (q, ans))),
    l.2.2.1.push (.inr (q, ans)), l.2.2.2)

def drawStep (seed : Seed) (l : Live) : Live :=
  let u := seed l.2.2.2
  (receive (l.1, .inr (.inr u)), l.2.1.push (.inr (.inr u)), l.2.2.1, l.2.2.2 + 1)

def advance (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (seed : Seed) : Replay → Replay
  | .inr d => .inr d
  | .inl l =>
    match action render l.1 with
    | .inl (.inl q) => .inl (evalStep profile l q)
    | .inl (.inr q) => .inl (cutStep policy l q)
    | .inr (.inl _) => .inl (drawStep seed l)
    | .inr (.inr D) => .inr (l.2.1, D, l.2.2.1.1)

def stateAgrees (base : ℕ) (start : State) : Replay → Prop
  | .inl l => base ≤ l.2.1.1 ∧ Calls.scan receive base start l.2.1 = l.1
  | .inr _ => True

theorem advance_agrees (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (seed : Seed) (base : ℕ) (start : State) (r : Replay) (hr : stateAgrees base start r) :
    stateAgrees base start (advance render profile policy seed r) := by
  rcases r with l | d
  · have h : base ≤ l.2.1.1 ∧ Calls.scan receive base start l.2.1 = l.1 := hr
    have hPush (e : Event 2) : base ≤ (l.2.1.push e).1 ∧
        Calls.scan receive base start (l.2.1.push e) = receive (l.1, e) :=
      ⟨h.1.trans (Nat.le_succ _), by rw [Calls.scan_push _ _ _ _ _ h.1, h.2]⟩
    rcases ha : action render l.1 with (q | q) | (_ | D)
    · simp only [advance, ha, stateAgrees, evalStep]
      exact hPush _
    · simp only [advance, ha, stateAgrees, cutStep]
      exact hPush _
    · simp only [advance, ha, stateAgrees, drawStep]
      exact hPush _
    · simp [advance, ha, stateAgrees]
  · simp [advance, stateAgrees]

theorem erase_advance (render : State → Division 2) (hrender : Measurable render)
    (profile : Profile 2) (policy : CutPolicy 2) (seed : Seed) (base : ℕ) (start : State)
    (r : Replay) (hr : stateAgrees base start r) :
    (compile render hrender base start).advance profile policy seed (erase r) =
      erase (advance render profile policy seed r) := by
  rcases r with l | d
  · have h : base ≤ l.2.1.1 ∧ Calls.scan receive base start l.2.1 = l.1 := hr
    have ha : (compile render hrender base start).next l.2.1 = action render l.1 :=
      congrArg (action render) h.2
    rcases hstep : action render l.1 with (q | q) | (_ | D) <;>
      simp [erase, Protocol.advance, ha, advance, hstep, evalStep, cutStep, drawStep]
  · rfl

def run (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (seed : Seed) (r : Replay) : ℕ → Replay
  | 0 => r
  | t + 1 => advance render profile policy seed (run render profile policy seed r t)

theorem run_agrees (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (seed : Seed) (base : ℕ) (start : State) (r : Replay) (hr : stateAgrees base start r) (t : ℕ) :
    stateAgrees base start (run render profile policy seed r t) := by
  induction t with
  | zero => exact hr
  | succ t ih => exact advance_agrees render profile policy seed base start _ ih

theorem erase_run (render : State → Division 2) (hrender : Measurable render)
    (profile : Profile 2) (policy : CutPolicy 2) (seed : Seed) (base : ℕ) (start : State)
    (r : Replay) (hr : stateAgrees base start r) (t : ℕ) :
    (compile render hrender base start).runFrom profile policy seed (erase r) t =
      erase (run render profile policy seed r t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Protocol.runFrom, ih, erase_advance _ _ _ _ _ _ _ _
      (run_agrees render profile policy seed base start r hr t)]
    rfl

theorem erase_run_from_entry (render : State → Division 2) (hrender : Measurable render)
    (profile : Profile 2) (policy : CutPolicy 2) (seed : Seed) (entry : State)
    (hist : History 2) (transcript : QueryHistory 2) (draws t : ℕ) :
    (compile render hrender hist.1 entry).runFrom profile policy seed
      (.running hist transcript draws) t =
      erase (run render profile policy seed (.inl (entry, hist, transcript, draws)) t) :=
  erase_run render hrender profile policy seed hist.1 entry (.inl (entry, hist, transcript, draws))
    ⟨le_rfl, Calls.scan_of_le receive hist.1 entry hist le_rfl⟩ t

theorem run_add (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (seed : Seed) (r : Replay) (t u : ℕ) :
    run render profile policy seed r (t + u) =
      run render profile policy seed (run render profile policy seed r t) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Nat.add_succ, run, run, ih]

/-- The initial state contains only the original span, labels and weight. -/
def initial (I : Interval) (a b : Agent 2) (α : ℝ) : State :=
  (0, (I, a, b), ((I.1, I.2.1), 0, 0, α), (I.1, fun _ => I.1, fun _ => I.1, fun _ => 0))

theorem measurable_initial :
    Measurable (fun z : Interval × Agent 2 × Agent 2 × ℝ =>
      initial z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let Z := Interval × Agent 2 × Agent 2 × ℝ
  have hI : Measurable (fun z : Z => z.1) := measurable_fst
  have hM : Measurable (fun z : Z => ((z.1.1, z.1.2.1), (0 : ℝ), (0 : ℝ), z.2.2.2)) :=
    (hI.fst.prodMk hI.snd.fst).prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_snd.snd.snd))
  have hz : Measurable (fun z : Z => fun _ : Slot => z.1.1) := Measurable.of_eval fun _ => hI.fst
  exact measurable_const.prodMk ((hI.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk
    (hM.prodMk (hI.fst.prodMk (hz.prodMk (hz.prodMk measurable_const)))))

private theorem hasCut_push {h : History 2} {x : Point} (hx : h.HasCut x) (e : Event 2) :
    (h.push e).HasCut x := by
  obtain ⟨j, q, hj⟩ := hx
  exact ⟨j.succ, q, by simpa [History.push] using hj⟩

private theorem hasCut_last (h : History 2) (q : CutQuery 2) (x : Point) :
    (h.push (.inr (.inl (q, x)))).HasCut x :=
  ⟨⟨0, Nat.zero_lt_succ _⟩, q, rfl⟩

def anchored (I : Interval) (span : Point × Point) (hist : History 2) : Prop :=
  I.1 ≤ span.1 ∧ span.2 ≤ I.2.1 ∧ (span.1 = I.1 ∨ hist.HasCut span.1) ∧
    (span.2 = I.2.1 ∨ hist.HasCut span.2)

theorem anchored_push {I : Interval} {span : Point × Point} {h : History 2}
    (ha : anchored I span h) (e : Event 2) : anchored I span (h.push e) :=
  ⟨ha.1, ha.2.1, ha.2.2.1.imp id (fun h => hasCut_push h e), ha.2.2.2.imp id (fun h => hasCut_push h e)⟩

def ready (l : Live) : Prop :=
  (l.1.1 = 4 ∧ (bisect l.1.2).largeMass = 0) ∨
  (l.1.1 = 5 ∧ 0 < (bisect l.1.2).largeMass ∧ 1 / 4 ≤ (bisect l.1.2).fraction)

theorem initial_evals (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (I : Interval) (a b : Agent 2) (α : ℝ)
    (hist : History 2) (tr : QueryHistory 2) (d : ℕ) :
    let l : Live := (initial I a b α, hist, tr, d)
    let qa : EvalQuery 2 := (a, I.1, I.2.1)
    let qb : EvalQuery 2 := (b, I.1, I.2.1)
    let l' := evalStep profile (evalStep profile l qa) qb
    (∀ seed, run render profile policy seed (.inl l) 2 = .inl l') ∧
      l'.1.2.1 = (I, a, b) ∧
      bisect l'.1.2 = ((I.1, I.2.1), (profile a).eval I.1 I.2.1, (profile b).eval I.1 I.2.1, α) ∧
      l'.1.1 = measuredPhase (bisect l'.1.2) ∧ l'.2.2.1.1 = tr.1 + 2 ∧ l'.2.2.2 = d := by
  exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bisect_pair (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (hp : policy.Legal profile) (l : Live)
    (hphase : l.1.1 = 2)
    (hs : Valid profile (small l.1.2) (large l.1.2) (bisect l.1.2))
    (hfrac : (bisect l.1.2).fraction < 1 / 4)
    (hanchor : anchored l.1.2.1.1 (bisect l.1.2).span l.2.1) :
    ∃ l' : Live, (∀ seed, run render profile policy seed (.inl l) 2 = .inl l') ∧
      l'.1.2.1 = l.1.2.1 ∧ l'.1.1 = loopPhase (bisect l'.1.2) ∧
      l'.2.2.1.1 = l.2.2.1.1 + 2 ∧ l'.2.2.2 = l.2.2.2 ∧
      Valid profile (small l'.1.2) (large l'.1.2) (bisect l'.1.2) ∧
      (bisect l'.1.2).fraction = 2 * (bisect l.1.2).fraction ∧
      (bisect l'.1.2).fraction * (bisect l'.1.2).smallMass =
        (bisect l.1.2).fraction * (bisect l.1.2).smallMass ∧
      (bisect l'.1.2).fraction * (bisect l'.1.2).largeMass ≤
        (bisect l.1.2).fraction * (bisect l.1.2).largeMass ∧
      anchored l'.1.2.1.1 (bisect l'.1.2).span l'.2.1 := by
  rcases l with ⟨⟨tag, f⟩, h, tr, d⟩
  change tag = 2 at hphase
  subst tag
  let q := halve (small f) (bisect f)
  let y := policy.reply (tr, q)
  let e₁ : Event 2 := .inr (.inl (q, y))
  let w := inspect (large f) (bisect f) y
  let e₂ : Event 2 := .inl (w, (profile (large f)).eval (bisect f).span.1 y)
  let f₁ := cutStep policy ((2, f), h, tr, d) q
  let f₂ := evalStep profile f₁ w
  have hy : q.Answers profile y := hp _ _ (halve_feasible hs)
  obtain ⟨_, _, hv, hl, hr, hhL, hhR, hα, hA, hB⟩ := keep_spec hs hfrac hy
  have hh (x : Point) (hx : x = y) : (h.push e₁ |>.push e₂).HasCut x := by
    rw [hx]
    exact hasCut_push (hasCut_last h q y) e₂
  have hpast (x : Point) (hx : h.HasCut x) : (h.push e₁ |>.push e₂).HasCut x :=
    hasCut_push (hasCut_push hx e₁) e₂
  have haL : (keep (bisect f) y ((profile (large f)).eval (bisect f).span.1 y)).span.1 =
      f.1.1.1 ∨ (h.push e₁ |>.push e₂).HasCut
        (keep (bisect f) y ((profile (large f)).eval (bisect f).span.1 y)).span.1 := by
    rcases hhL with hx | hx
    · rw [hx]
      exact hanchor.2.2.1.imp id (fun he => hpast _ he)
    · exact Or.inr (hh _ hx)
  have haR : (keep (bisect f) y ((profile (large f)).eval (bisect f).span.1 y)).span.2 =
      f.1.1.2.1 ∨ (h.push e₁ |>.push e₂).HasCut
        (keep (bisect f) y ((profile (large f)).eval (bisect f).span.1 y)).span.2 := by
    rcases hhR with hx | hx
    · rw [hx]
      exact hanchor.2.2.2.imp id (fun he => hpast _ he)
    · exact Or.inr (hh _ hx)
  exact ⟨f₂, fun _ => rfl, rfl, rfl, rfl, rfl, hv, hα, hA, hB,
    hanchor.1.trans hl, hr.trans hanchor.2.1, haL, haR⟩

private theorem ready_of_quarter (profile : Profile 2) (l : Live)
    (hs : Valid profile (small l.1.2) (large l.1.2) (bisect l.1.2))
    (hphase : l.1.1 = loopPhase (bisect l.1.2))
    (ht : (bisect l.1.2).largeMass ≤ 0 ∨ 1 / 4 ≤ (bisect l.1.2).fraction) : ready l := by
  let s := bisect l.1.2
  change l.1.1 = loopPhase s at hphase
  have hn : 0 ≤ s.largeMass := hs.2.2.2.2.2.symm ▸ measureReal_nonneg
  by_cases hz : s.largeMass ≤ 0
  · exact Or.inl ⟨by simpa only [loopPhase, ite_eq_left hz] using hphase, le_antisymm hz hn⟩
  · have hf : 1 / 4 ≤ s.fraction := ht.resolve_left hz
    exact Or.inr ⟨by simpa only [loopPhase, ite_eq_right hz, ite_eq_right (not_lt_of_ge hf)]
      using hphase, lt_of_not_ge hz, hf⟩


def stepLegal (render : State → Division 2) (profile : Profile 2) : Replay → Prop
  | .inr _ => True
  | .inl l =>
    match action render l.1 with
    | .inl (.inl q) => q.2.1 ≤ q.2.2
    | .inl (.inr q) => q.Feasible profile
    | .inr _ => True

private theorem bisect_paid_legal (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (hp : policy.Legal profile) (l : Live) (htag : l.1.1 = 2)
    (hs : Valid profile (small l.1.2) (large l.1.2) (bisect l.1.2))
    (hfrac : (bisect l.1.2).fraction < 1 / 4) (seed : Seed) (t : ℕ) (ht : t < 2) :
    stepLegal render profile (run render profile policy seed (.inl l) t) := by
  rcases l with ⟨⟨tag,f⟩,h,tr,d⟩
  change tag=2 at htag
  subst tag
  have hf : (halve (small f) (bisect f)).Feasible profile := halve_feasible hs
  interval_cases t
  · exact hf
  · have hy := hp tr _ hf
    exact (keep_spec hs hfrac hy).1.le


/-- The finite bisection phase stops by the first quarter crossing, or earlier
when the larger claimant has zero mass on the kept span. -/
theorem bisect_until_ready (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (hp : policy.Legal profile) (k : ℕ) (l : Live)
    (hs : Valid profile (small l.1.2) (large l.1.2) (bisect l.1.2))
    (hphase : l.1.1 = loopPhase (bisect l.1.2))
    (hlim : 1 / 4 ≤ (2 : ℝ)^k * (bisect l.1.2).fraction)
    (hanchor : anchored l.1.2.1.1 (bisect l.1.2).span l.2.1) :
    ∃ j ≤ k, ∃ l' : Live, (∀ seed, run render profile policy seed (.inl l) (2*j) = .inl l') ∧
      l'.1.2.1 = l.1.2.1 ∧ ready l' ∧ l'.2.2.1.1 = l.2.2.1.1 + 2*j ∧
      l'.2.2.2 = l.2.2.2 ∧ Valid profile (small l'.1.2) (large l'.1.2) (bisect l'.1.2) ∧
      (bisect l'.1.2).fraction * (bisect l'.1.2).smallMass =
        (bisect l.1.2).fraction * (bisect l.1.2).smallMass ∧
      (bisect l'.1.2).fraction * (bisect l'.1.2).largeMass ≤
        (bisect l.1.2).fraction * (bisect l.1.2).largeMass ∧
      anchored l'.1.2.1.1 (bisect l'.1.2).span l'.2.1 ∧
      ∀ seed t, t < 2*j → stepLegal render profile (run render profile policy seed (.inl l) t) := by
  induction k generalizing l with
  | zero =>
    have hq : 1 / 4 ≤ (bisect l.1.2).fraction := by simpa only [pow_zero, one_mul] using hlim
    exact ⟨0, le_rfl, l, fun _ => rfl, rfl, ready_of_quarter profile l hs hphase (Or.inr hq),
      rfl, rfl, hs, rfl, le_rfl, hanchor, by intros; omega⟩
  | succ k ih =>
    by_cases h : (bisect l.1.2).largeMass ≤ 0 ∨ 1 / 4 ≤ (bisect l.1.2).fraction
    · exact ⟨0, Nat.zero_le _, l, fun _ => rfl, rfl, ready_of_quarter profile l hs hphase h,
        rfl, rfl, hs, rfl, le_rfl, hanchor, by intros; omega⟩
    have hN := (not_or.mp h).1
    have hq := lt_of_not_ge (not_or.mp h).2
    have h2 : l.1.1 = 2 := by simpa only [loopPhase, ite_eq_right hN, ite_eq_left hq] using hphase
    obtain ⟨l₁, hrun, hctx, hp₁, hn₁, hd₁, hv₁, hf₁, hM₁, hN₁, ha₁⟩ :=
      bisect_pair render profile policy hp l h2 hs hq hanchor
    have hlim₁ : 1 / 4 ≤ (2 : ℝ)^k * (bisect l₁.1.2).fraction := by
      rw [hf₁, ← mul_assoc, ← pow_succ]
      exact hlim
    obtain ⟨j, hj, l₂, hrun₂, hctx₂, hready, hn₂, hd₂, hv₂, hM₂, hN₂, ha₂, hbefore⟩ :=
      ih l₁ hv₁ hp₁ hlim₁ ha₁
    refine ⟨j+1, by omega, l₂, ?_, hctx₂.trans hctx, hready, by omega, hd₂.trans hd₁,
      hv₂, hM₂.trans hM₁, hN₂.trans hN₁, ha₂, ?_⟩
    · intro seed
      rw [show 2 * (j+1) = 2 + 2*j by omega, run_add, hrun, hrun₂]
    · intro seed t ht
      by_cases hsmall : t < 2
      · exact bisect_paid_legal render profile policy hp l h2 hs hq seed t hsmall
      · rw [show t = 2 + (t-2) by omega, run_add, hrun]
        apply hbefore
        omega

theorem action_draw (render : State → Division 2) (s : State)
    (ha : 5 ≤ s.1) (hb : s.1 ≤ 8) : action render s = .inr (.inl ()) := by
  rcases s with ⟨j, f⟩
  change 5 ≤ j at ha
  change j ≤ 8 at hb
  interval_cases j <;> rfl

theorem receive_draw (s : State) (ha : 5 ≤ s.1) (hb : s.1 ≤ 8) (u : Point) :
    (receive (s, .inr (.inr u))).1 = s.1 + 1 := by
  rcases s with ⟨j, f⟩
  change 5 ≤ j at ha
  change j ≤ 8 at hb
  interval_cases j <;> rfl

theorem action_terminal (render : State → Division 2) (s : State)
    (ht : 17 ≤ s.1) : action render s = .inr (.inr (render s)) := by
  rcases s with ⟨j, f⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 5 := ⟨j-5, by change 17 ≤ j at ht; omega⟩
  have h : ¬ k < 12 := by change 17 ≤ k + 5 at ht; omega
  simp [action, show ¬k < 4 by omega, show ¬k < 8 by omega, h]

theorem action_paid (render : State → Division 2) (s : State)
    (ht : s.1 ≤ 4 ∨ (9 ≤ s.1 ∧ s.1 ≤ 16)) : ∃ q, action render s = .inl q := by
  rcases s with ⟨j, f⟩
  rcases ht with hj | ⟨h₁, h₂⟩
  · change j ≤ 4 at hj
    interval_cases j <;> exact ⟨_, rfl⟩
  · change 9 ≤ j at h₁
    change j ≤ 16 at h₂
    interval_cases j <;> exact ⟨_, rfl⟩

theorem draws_to_paid (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (seed : Seed) (k : ℕ) (hk : k ≤ 4) (l : Live)
    (hstart : l.1.1 + k = 9) :
    ∃ out : Live, run render profile policy seed (.inl l) k = .inl out ∧
      out.1.1 = 9 ∧ out.2.2.1 = l.2.2.1 ∧ out.2.2.2 = l.2.2.2 + k := by
  induction k generalizing l with
  | zero => exact ⟨l, rfl, by omega, rfl, rfl⟩
  | succ k ih =>
    have hlo : 5 ≤ l.1.1 := by omega
    have hhi : l.1.1 ≤ 8 := by omega
    let l₁ := drawStep seed l
    have hn : l₁.1.1 = l.1.1 + 1 := receive_draw l.1 hlo hhi (seed l.2.2.2)
    have hr : run render profile policy seed (.inl l) 1 = .inl l₁ := by
      simp [run, advance, action_draw render l.1 hlo hhi, l₁]
    obtain ⟨out, hou, htag, htr, hd⟩ := ih (by omega) l₁ (by omega)
    refine ⟨out, ?_, htag, htr, ?_⟩
    · rw [show k + 1 = 1 + k by omega, run_add, hr, hou]
    · change out.2.2.2 = l.2.2.2 + (k+1)
      change out.2.2.2 = l.2.2.2 + 1 + k at hd
      omega

theorem live_progress (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (seed : Seed) (l : Live) :
    ∃ t ≤ 5, l.2.2.1.1 < (erase (run render profile policy seed (.inl l) t)).queryCount ∨
      ∃ h D q, erase (run render profile policy seed (.inl l) t) = .returned h D q := by
  have advance_paid (r : Live) (q : Query 2) (ha : action render r.1 = .inl q) :
      (erase (run render profile policy seed (.inl r) 1)).queryCount = r.2.2.1.1+1 := by
    cases q <;> simp [run, advance, ha, erase, RunState.queryCount, evalStep, cutStep, QueryHistory.push]
  by_cases hlow : l.1.1 ≤ 4 ∨ (9 ≤ l.1.1 ∧ l.1.1 ≤ 16)
  · obtain ⟨q, hq⟩ := action_paid render l.1 hlow
    exact ⟨1, by decide, Or.inl (by rw [advance_paid l q hq]; omega)⟩
  by_cases hhigh : 17 ≤ l.1.1
  · use 1, (by decide)
    exact Or.inr ⟨l.2.1, render l.1, l.2.2.1.1, by
      simp [run, advance, action_terminal render l.1 hhigh, erase]⟩
  · let k := 9 - l.1.1
    have hk : k ≤ 4 := by dsimp [k]; omega
    have hs : l.1.1+k = 9 := by dsimp [k]; omega
    obtain ⟨out, hrun, htag, htr, _⟩ := draws_to_paid render profile policy seed k hk l hs
    obtain ⟨q, hq⟩ := action_paid render out.1 (Or.inr ⟨by omega, by omega⟩)
    refine ⟨k+1, by omega, Or.inl ?_⟩
    rw [run_add, hrun, advance_paid out q hq, htr]
    omega

private def drawFour (seed : Seed) (l : Live) : Live :=
  drawStep seed (drawStep seed (drawStep seed (drawStep seed l)))

theorem draw_four (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (seed : Seed) (l : Live) (htag : l.1.1 = 5) :
    let out := drawFour seed l
    run render profile policy seed (.inl l) 4 = .inl out ∧ out.1.1 = 9 ∧
      out.1.2.1 = l.1.2.1 ∧ bisect out.1.2 = bisect l.1.2 ∧
      tape out.1.2 = WeightedTwoRetry.block l.2.2.2 seed ∧
      replies out.1.2 = (fun _ => (bisect l.1.2).span.1) ∧
      out.2.2.1 = l.2.2.1 ∧ out.2.2.2 = l.2.2.2 + 4 ∧
      ∀ x, l.2.1.HasCut x → out.2.1.HasCut x := by
  rcases l with ⟨⟨tag, f⟩, h, tr, d⟩
  change tag = 5 at htag
  subst tag
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_⟩
  · funext i
    fin_cases i <;>
      simp [drawFour, drawStep, receive, drawAnswer, tape, Function.update,
        WeightedTwoRetry.block, Nat.add_assoc]
  · simp [drawFour, drawStep, Nat.add_assoc]
  · intro x hx
    exact hasCut_push (hasCut_push (hasCut_push (hasCut_push hx _) _) _) _

theorem cut_action_at (render : State → Division 2) (s : State) (i : Slot)
    (htag : s.1 = 9 + i.val) :
    action render s = .inl (WeightedTwoTrial.cutAction (requestCut s.2) i) := by
  rcases s with ⟨tag, f⟩
  change tag = 9 + i.val at htag
  subst tag
  have ha : 9 + i.val = (i.val + 4) + 5 := by omega
  rw [ha]
  have h₀ : ¬ i.val + 4 < 4 := by omega
  have h₁ : i.val + 4 < 8 := by have := i.isLt; omega
  simp only [action, ite_eq_right h₀, dite_eq_left h₁]
  congr 2

theorem eval_action_at (render : State → Division 2) (s : State) (i : Slot)
    (htag : s.1 = 13 + i.val) :
    action render s = askEval (WeightedTwoTrial.evalAction (requestEval s.2) i) := by
  rcases s with ⟨tag, f⟩
  change tag = 13 + i.val at htag
  subst tag
  have ha : 13 + i.val = (i.val + 8) + 5 := by omega
  rw [ha]
  have h₀ : ¬ i.val + 8 < 4 := by omega
  have h₁ : ¬ i.val + 8 < 8 := by omega
  have h₂ : i.val + 8 < 12 := by have := i.isLt; omega
  simp only [action, ite_eq_right h₀, dite_eq_right h₁, dite_eq_left h₂]
  congr 2

private theorem receive_cut_slot (s : State) (i : Slot) (e : Event 2)
    (htag : s.1 = 9 + i.val) :
    receive (s, e) =
      (s.1+1, s.2.1, bisect s.2, mark s.2, tape s.2,
        rememberCut i (replies s.2) e, masses s.2) := by
  rcases s with ⟨tag, f⟩
  change tag = 9 + i.val at htag
  subst tag
  have ha : 9 + i.val = (i.val + 4) + 5 := by omega
  rw [ha]
  have h₀ : ¬ i.val + 4 < 4 := by omega
  have h₁ : i.val + 4 < 8 := by have := i.isLt; omega
  simp only [receive, dite_eq_right h₀, dite_eq_left h₁]
  congr 5

private abbrev OfferData := (Fin 8 → Point) × (Slot → PhysicalArcTrial.Span)

private def oneFragment (a b : Point) : Slot → PhysicalArcTrial.Span :=
  ![(a,b), (a,a), (a,a), (a,a)]

private def arcData (f : Frame) : OfferData :=
  let I := f.1.1
  let s := bisect f
  let E := PhysicalArcTrial.endpoint s.span s.fraction (tape f) (replies f)
  (![I.1, I.2.1, s.span.1, s.span.2, E 0, E 1, E 2, E 3],
    (requestEval f).2)

private def prefixData (f : Frame) : OfferData :=
  let I := f.1.1
  let s := bisect f
  (![I.1, I.2.1, s.span.1, mark f, I.1, I.1, I.1, I.1],
    oneFragment s.span.1 (mark f))

private def zeroData (entire : Bool) (f : Frame) : OfferData :=
  let I := f.1.1
  (![I.1, I.2.1, I.1, I.1, I.1, I.1, I.1, I.1],
    oneFragment I.1 (if entire then I.2.1 else I.1))

private def offerData (j : ℕ) (f : Frame) : OfferData :=
  if j = 17 then arcData f
  else if j = 18 then prefixData f
  else zeroData (j = 19) f

def rendererInput (swap : Bool) (s : State) : WeightedTwoRender.Input :=
  let f := s.2
  let pair := if swap then (large f, small f) else (small f, large f)
  (f.1.1, pair, offerData s.1 f)

def render (swap : Bool) (s : State) : Division 2 :=
  WeightedTwoRender.renderCake (rendererInput swap s)

private theorem measurable_oneFragment :
    Measurable (fun z : Point × Point => oneFragment z.1 z.2) := by
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · exact measurable_id
  · exact measurable_fst.prodMk measurable_fst
  · exact measurable_fst.prodMk measurable_fst
  · exact measurable_fst.prodMk measurable_fst

private theorem measurable_arcData : Measurable arcData := by
  have he (i : Slot) : Measurable (fun f : Frame =>
      PhysicalArcTrial.endpoint (bisect f).span (bisect f).fraction (tape f) (replies f) i) :=
    (WeightedTwoTrial.measurable_endpoint i).comp (measurable_snd.fst.fst.prodMk
      (measurable_snd.fst.snd.snd.snd.prodMk (measurable_snd.snd.snd.fst.prodMk
        measurable_snd.snd.snd.snd.fst)))
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) measurable_requestEval.snd
  fin_cases i
  · exact measurable_fst.fst.fst
  · exact measurable_fst.fst.snd.fst
  · exact measurable_snd.fst.fst.fst
  · exact measurable_snd.fst.fst.snd
  · exact he 0
  · exact he 1
  · exact he 2
  · exact he 3

private theorem measurable_prefixData : Measurable prefixData := by
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_)
    (measurable_oneFragment.comp (measurable_snd.fst.fst.fst.prodMk measurable_snd.snd.fst))
  fin_cases i
  · exact measurable_fst.fst.fst
  · exact measurable_fst.fst.snd.fst
  · exact measurable_snd.fst.fst.fst
  · exact measurable_snd.snd.fst
  all_goals exact measurable_fst.fst.fst

private theorem measurable_zeroData (entire : Bool) : Measurable (zeroData entire) := by
  have hr : Measurable (fun f : Frame => if entire then f.1.1.2.1 else f.1.1.1) := by
    cases entire
    · exact measurable_fst.fst.fst
    · exact measurable_fst.fst.snd.fst
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_)
    (measurable_oneFragment.comp (measurable_fst.fst.fst.prodMk hr))
  fin_cases i
  · exact measurable_fst.fst.fst
  · exact measurable_fst.fst.snd.fst
  all_goals exact measurable_fst.fst.fst

theorem measurable_render (swap : Bool) : Measurable (render swap) := by
  apply WeightedTwoRender.measurable_renderCake.comp
  apply measurable_from_prod_countable_right
  intro j
  have hp : Measurable (fun f : Frame => if swap then (large f, small f) else (small f, large f)) := by
    cases swap
    · exact measurable_fst.snd
    · exact measurable_fst.snd.snd.prodMk measurable_fst.snd.fst
  have hd : Measurable (offerData j) := by
    by_cases ha : j = 17
    · have he : offerData j = arcData := by funext f; rw [offerData, ite_eq_left ha]
      exact he ▸ measurable_arcData
    by_cases hb : j = 18
    · have he : offerData j = prefixData := by
        funext f; rw [offerData, ite_eq_right ha, ite_eq_left hb]
      exact he ▸ measurable_prefixData
    · have he : offerData j = zeroData (j = 19) := by
        funext f; rw [offerData, ite_eq_right ha, ite_eq_right hb]
      exact he ▸ measurable_zeroData _
  exact measurable_fst.fst.prodMk (hp.prodMk hd)

private def cutSlot (profile : Profile 2) (policy : CutPolicy 2) (l : Live) (i : Slot) : Live :=
  (WeightedTwoTrial.cutAction (requestCut l.1.2) i).elim (evalStep profile l) (cutStep policy l)

private theorem cutSlot_agrees (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (seed : Seed) (l : Live) (i : Slot)
    (htag : l.1.1 = 9 + i.val) :
    let l' := cutSlot profile policy l i
    advance render profile policy seed (.inl l) = .inl l' ∧
      l'.1.1 = l.1.1 + 1 ∧ l'.1.2.1 = l.1.2.1 ∧
      bisect l'.1.2 = bisect l.1.2 ∧ tape l'.1.2 = tape l.1.2 ∧
      (replies l'.1.2, l'.2.2.1) = WeightedTwoTrial.cutStep profile policy
        (requestCut l.1.2) i (replies l.1.2, l.2.2.1) ∧ l'.2.2.2 = l.2.2.2 ∧
      (∀ x, l.2.1.HasCut x → l'.2.1.HasCut x) ∧
      ∀ q, PhysicalArcTrial.cutRequest (small l.1.2) (bisect l.1.2).span
          (bisect l.1.2).smallMass (bisect l.1.2).fraction (tape l.1.2) i = .inl q →
        l'.2.1.HasCut (replies l'.1.2 i) := by
  have ha := cut_action_at render l.1 i htag
  have hh (e : Event 2) := receive_cut_slot l.1 i e htag
  dsimp only [cutSlot]
  rcases hq : WeightedTwoTrial.cutAction (requestCut l.1.2) i with q | q
  · simp only [Sum.elim_inl, WeightedTwoTrial.cutStep, hq]
    let e : Event 2 := .inl (q, (profile q.1).eval q.2.1 q.2.2)
    refine ⟨by simp [advance, ha, hq], ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · exact congrArg Prod.fst (hh e)
    · have he := congrArg (fun s : State => s.2.1) (hh e)
      exact he
    · have he := congrArg (fun s : State => bisect s.2) (hh e)
      exact he
    · have he := congrArg (fun s : State => tape s.2) (hh e)
      exact he
    · change (replies (receive (l.1, e)).2, _) = _
      rw [hh e]
      rfl
    · exact fun x hx => hasCut_push hx e
    · intro q' hq'
      have hs : WeightedTwoTrial.cutAction (requestCut l.1.2) i = .inr q' := by
        simp [WeightedTwoTrial.cutAction, requestCut, hq']
      rw [hq] at hs
      contradiction
  · simp only [Sum.elim_inr, WeightedTwoTrial.cutStep, hq]
    let y := policy.reply (l.2.2.1, q)
    let e : Event 2 := .inr (.inl (q, y))
    refine ⟨by simp [advance, ha, hq], ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · exact congrArg Prod.fst (hh e)
    · have he := congrArg (fun s : State => s.2.1) (hh e)
      exact he
    · have he := congrArg (fun s : State => bisect s.2) (hh e)
      exact he
    · have he := congrArg (fun s : State => tape s.2) (hh e)
      exact he
    · change (replies (receive (l.1, e)).2, _) = _
      rw [hh e]
      rfl
    · exact fun x hx => hasCut_push hx e
    · intro q' _
      have hy : replies (cutStep policy l q).1.2 i = y := by
        change replies (receive (l.1, e)).2 i = y
        rw [hh e]
        exact Function.update_self _ _ _
      rw [hy]
      exact hasCut_last l.2.1 q y

theorem cut_prefix (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (seed : Seed) (l : Live) (htag : l.1.1 = 9)
    (hzero : replies l.1.2 = fun _ => (bisect l.1.2).span.1) (k : ℕ) (hk : k ≤ 4) :
    ∃ out : Live, run render profile policy seed (.inl l) k = .inl out ∧
      out.1.1 = 9 + k ∧ out.1.2.1 = l.1.2.1 ∧
      bisect out.1.2 = bisect l.1.2 ∧ tape out.1.2 = tape l.1.2 ∧
      (replies out.1.2, out.2.2.1) =
        WeightedTwoTrial.cutSteps profile policy (requestCut l.1.2) l.2.2.1 k ∧
      out.2.2.2 = l.2.2.2 ∧
      (∀ x, l.2.1.HasCut x → out.2.1.HasCut x) ∧
      ∀ (i : Slot) q, i.val < k →
        PhysicalArcTrial.cutRequest (small l.1.2) (bisect l.1.2).span
          (bisect l.1.2).smallMass (bisect l.1.2).fraction (tape l.1.2) i = .inl q →
        out.2.1.HasCut (replies out.1.2 i) := by
  induction k with
  | zero =>
    refine ⟨l, rfl, by omega, rfl, rfl, rfl, ?_, rfl, fun _ h => h, ?_⟩
    · rw [WeightedTwoTrial.cutSteps, hzero]
      rfl
    · intro i q hi; omega
  | succ k ih =>
    have hk' : k < 4 := by omega
    obtain ⟨past, hr, hp, hctx, hB, htape, hcut, hd, hpast, hrec⟩ := ih (by omega)
    let i : Slot := ⟨k, hk'⟩
    let out := cutSlot profile policy past i
    have hreq : requestCut past.1.2 = requestCut l.1.2 := by
      unfold requestCut small
      rw [hctx, hB, htape]
    obtain ⟨ha, hstatus, hctx', hB', htape', hcut', hd', hpast', hrec'⟩ :=
      cutSlot_agrees render profile policy seed past i hp
    refine ⟨out, ?_, by change (cutSlot profile policy past i).1.1 = _; omega,
      hctx'.trans hctx, hB'.trans hB, htape'.trans htape, ?_, hd'.trans hd,
      fun x hx => hpast' x (hpast x hx), ?_⟩
    · rw [run, hr, ha]
    · change (replies (cutSlot profile policy past i).1.2, _) = _
      rw [hcut', hreq, hcut, WeightedTwoTrial.cutSteps, dite_eq_left hk']
    · intro j q hj hq
      by_cases he : j = i
      · subst j
        apply hrec' q
        unfold small
        rwa [hctx, hB, htape]
      · have hlt : j.val < k := by
          by_contra! hh
          exact he (Fin.ext (by dsimp [i]; omega))
        have hx := hpast' (replies past.1.2 j) (hrec j q hlt hq)
        have heq : replies out.1.2 j = replies past.1.2 j := by
          have hrep := congrArg Prod.fst hcut'
          change replies (cutSlot profile policy past i).1.2 = _ at hrep
          rw [hrep]
          unfold WeightedTwoTrial.cutStep
          cases WeightedTwoTrial.cutAction (requestCut past.1.2) i <;>
            simp [Function.update_of_ne he]
        rwa [heq]

private def evalFour (profile : Profile 2) (l : Live) : Live :=
  let z := requestEval l.1.2
  let q := WeightedTwoTrial.evalAction z
  evalStep profile (evalStep profile (evalStep profile (evalStep profile l (q 0)) (q 1)) (q 2)) (q 3)

theorem eval_four (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (seed : Seed) (l : Live) (htag : l.1.1 = 13) :
    let out := evalFour profile l
    let F := requestEval l.1.2
    run render profile policy seed (.inl l) 4 = .inl out ∧
      out.1.2.1 = l.1.2.1 ∧ bisect out.1.2 = bisect l.1.2 ∧
      tape out.1.2 = tape l.1.2 ∧ replies out.1.2 = replies l.1.2 ∧
      out.2.2.1 = WeightedTwoTrial.evalSteps profile F l.2.2.1 4 ∧
      out.2.2.2 = l.2.2.2 ∧
      masses out.1.2 = WeightedTwoTrial.evalValues profile F ∧
      (∀ x, l.2.1.HasCut x → out.2.1.HasCut x) ∧
      out.1.1 = resultPhase l.1.2 (masses out.1.2) := by
  classical
  rcases l with ⟨⟨tag, f⟩, h, tr, d⟩
  change tag = 13 at htag
  subst tag
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · funext i
    fin_cases i <;> simp [evalFour, evalStep, receive, evalAnswer, masses,
      WeightedTwoTrial.evalValues, Function.update]
  · intro x hx
    exact hasCut_push (hasCut_push (hasCut_push (hasCut_push hx _) _) _) _

theorem full_trial (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (seed : Seed) (l : Live) (htag : l.1.1 = 5) :
    let u := WeightedTwoRetry.block l.2.2.2 seed
    let s := bisect l.1.2
    let z : WeightedTwoTrial.CutInput := (small l.1.2, s.span, s.smallMass, s.fraction, u)
    let observed := WeightedTwoTrial.run profile policy l.2.2.1 (large l.1.2) z
    ∃ out : Live, run render profile policy seed (.inl l) 12 = .inl out ∧
      out.1.2.1 = l.1.2.1 ∧ bisect out.1.2 = s ∧ tape out.1.2 = u ∧
      replies out.1.2 = observed.2.1 ∧ masses out.1.2 = observed.2.2 ∧
      out.2.2.1 = observed.1 ∧ out.2.2.2 = l.2.2.2 + 4 ∧
      (∀ x, l.2.1.HasCut x → out.2.1.HasCut x) ∧
      (∀ i q, PhysicalArcTrial.cutRequest z.1 z.2.1 z.2.2.1 z.2.2.2.1 u i = .inl q →
        out.2.1.HasCut (observed.2.1 i)) ∧
      (out.1.1 = 17 ∨ out.1.1 = 5) ∧
      (out.1.1 = 17 ↔ accept s.fraction s.largeMass
        (fragments s.span s.fraction u observed.2.1) observed.2.2) := by
  classical
  dsimp only
  let l₁ := drawFour seed l
  obtain ⟨h₁, htag₁, hctx₁, hB₁, hu₁, hrep₁, hlog₁, hd₁, hpres₁⟩ :=
    draw_four render profile policy seed l htag
  change l₁.1.1 = 9 at htag₁
  have hreps : replies l₁.1.2 = fun _ => (bisect l₁.1.2).span.1 := by
    rw [hB₁]
    exact hrep₁
  obtain ⟨l₂, h₂, htag₂, hctx₂, hB₂, hu₂, hcut₂, hd₂, hpres₂, hrecord₂⟩ :=
    cut_prefix render profile policy seed l₁ htag₁ hreps 4 (by decide)
  let l₃ := evalFour profile l₂
  obtain ⟨h₃, hctx₃, hB₃, hu₃, hrep₃, hlog₃, hd₃, hmass₃, hpres₃, htag₃⟩ :=
    eval_four render profile policy seed l₂ htag₂
  let u := WeightedTwoRetry.block l.2.2.2 seed
  let s := bisect l.1.2
  let z : WeightedTwoTrial.CutInput := (small l.1.2, s.span, s.smallMass, s.fraction, u)
  have hz : requestCut l₁.1.2 = z := by
    unfold requestCut small z s u
    rw [hctx₁, hB₁, hu₁]
    rfl
  rw [hz, hlog₁] at hcut₂
  let V := WeightedTwoTrial.cutSteps profile policy z l.2.2.1 4
  have hr₂ : replies l₂.1.2 = V.1 := congrArg Prod.fst hcut₂
  have htr₂ : l₂.2.2.1 = V.2 := congrArg Prod.snd hcut₂
  have hF : requestEval l₂.1.2 = (large l.1.2, fragments s.span s.fraction u V.1) := by
    unfold requestEval large
    rw [hctx₂, hctx₁, hB₂, hB₁, hu₂, hu₁, hr₂]
  let observed := WeightedTwoTrial.run profile policy l.2.2.1 (large l.1.2) z
  have hrep : replies l₃.1.2 = observed.2.1 := hrep₃.trans hr₂
  have hmass : masses l₃.1.2 = observed.2.2 := by rwa [hF] at hmass₃
  have hlog : l₃.2.2.1 = observed.1 := by rwa [hF, htr₂] at hlog₃
  have hwork : run render profile policy seed (.inl l) 12 = .inl l₃ := by
    rw [show 12 = 4 + (4 + 4) by decide, run_add, h₁, run_add, h₂, h₃]
  refine ⟨l₃, hwork, hctx₃.trans (hctx₂.trans hctx₁), hB₃.trans (hB₂.trans hB₁),
    hu₃.trans (hu₂.trans hu₁), hrep, hmass, hlog, hd₃.trans (hd₂.trans hd₁),
    fun x hx => hpres₃ x (hpres₂ x (hpres₁ x hx)), ?_, ?_, ?_⟩
  · intro i q hr
    have hq := hrecord₂ i q i.isLt
    simp only [small, z, s, u] at hr
    unfold small at hq
    rw [hctx₁, hB₁, hu₁] at hq
    exact hpres₃ _ (hr₂ ▸ hq hr)
  · rw [htag₃, resultPhase]
    split <;> simp
  · rw [htag₃, resultPhase, hF, hB₂, hB₁, hmass]
    change (if accept s.fraction s.largeMass (fragments s.span s.fraction u V.1)
        observed.2.2 then 17 else 5) = 17 ↔
      accept s.fraction s.largeMass (fragments s.span s.fraction u V.1) observed.2.2
    split <;> simp_all only [Nat.reduceEqDiff, iff_true, false_iff]

private theorem interval_ae_closed (μ : CakeMeasure) (I : Interval) :
    I.points =ᵐ[μ.measure] Icc I.1 I.2.1 := by
  rcases I with ⟨a, b, l, r⟩
  cases l <;> cases r
  · exact Ioo_ae_eq_Icc
  · exact Ioc_ae_eq_Icc
  · exact Ico_ae_eq_Icc
  · rfl

def CutsRecorded (I : Interval) (h : History 2) (D : Division 2) : Prop :=
  ∀ j : Fin D.1, (∀ x ∈ ({(D.2 j).2.1, (D.2 j).2.2.1} : Finset Point),
    x = I.1 ∨ x = I.2.1 ∨ h.HasCut x)

def InputValid (x : WeightedTwoRender.Input) (h : History 2) : Prop :=
  x.2.1.1 ≠ x.2.1.2 ∧
  (∀ j, x.2.2.1 j ∈ Icc x.1.1 x.1.2.1) ∧
  x.1.1 ∈ range x.2.2.1 ∧ x.1.2.1 ∈ range x.2.2.1 ∧
  (∀ j, (x.2.2.2 j).1 ∈ range x.2.2.1 ∧ (x.2.2.2 j).2 ∈ range x.2.2.1) ∧
  ∀ y ∈ range x.2.2.1, y = x.1.1 ∨ y = x.1.2.1 ∨ h.HasCut y

/-- Exact output ownership with the two complementary atomless masses. -/
theorem rendered_masses (x : WeightedTwoRender.Input) (h : History 2) (hx : InputValid x h) :
    let D := WeightedTwoRender.renderCake x
    let offered := PhysicalArcTrial.offer x.2.2.2
    CanonicalCuts.CanonicalOn x.1 D ∧ D.1 ≤ 7 ∧ CutsRecorded x.1 h D ∧
      ∀ μ : CakeMeasure,
        μ.measure.real (D.piece x.2.1.1) = μ.measure.real offered ∧
        μ.measure.real (D.piece x.2.1.2) = μ.eval x.1.1 x.1.2.1 - μ.measure.real offered := by
  obtain ⟨hneq, hb, hl, hr, hf, hcut⟩ := hx
  obtain ⟨hc, hn, he, hm⟩ := WeightedTwoRender.renderCake_spec x hneq hb hl hr hf
  refine ⟨hc, hn, ?_, ?_⟩
  · intro j y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    exact hy.elim (fun e => hcut y (e.symm ▸ (he j).1)) (fun e => hcut y (e.symm ▸ (he j).2))
  · intro μ
    let F := PhysicalArcTrial.offer x.2.2.2
    have hF : MeasurableSet F := MeasurableSet.iUnion fun _ => measurableSet_Ico
    have hs : F ⊆ Icc x.1.1 x.1.2.1 := by
      intro z hz
      change z ∈ ⋃ j, Ico (x.2.2.2 j).1 (x.2.2.2 j).2 at hz
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      obtain ⟨a, ha⟩ := (hf j).1
      obtain ⟨b, hb'⟩ := (hf j).2
      exact ⟨(ha ▸ (hb a).1).trans hj.1, hj.2.le.trans (hb' ▸ (hb b).2)⟩
    have hdiff : (x.1.points \ F) =ᵐ[μ.measure] (Icc x.1.1 x.1.2.1 \ F) := by
      filter_upwards [interval_ae_closed μ x.1] with z hz
      exact congrArg (fun a : Prop => a ∧ z ∉ F) hz
    refine ⟨measureReal_congr (hm μ).1, ?_⟩
    rw [measureReal_congr ((hm μ).2.trans hdiff), measureReal_sdiff hs hF]
    rfl

private theorem offer_singleFragment (a b : Point) :
    PhysicalArcTrial.offer (oneFragment a b) = Ico a b := by
  ext z
  change (z ∈ ⋃ j : Slot, Ico ((oneFragment a b) j).1 ((oneFragment a b) j).2) ↔ _
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact hj
    all_goals
      change z ∈ Ico a a at hj
      exact (hj.2.not_ge hj.1).elim
  · exact fun h => ⟨0, h⟩

private theorem range_arcData (f : Frame) :
    let s := bisect f
    let E := PhysicalArcTrial.endpoint s.span s.fraction (tape f) (replies f)
    range (arcData f).1 =
      ({f.1.1.1, f.1.1.2.1, s.span.1, s.span.2} : Set Point) ∪ range E := by
  ext z
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi.symm)
    · exact Or.inl (Or.inr (Or.inl hi.symm))
    · exact Or.inl (Or.inr (Or.inr (Or.inl hi.symm)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr hi.symm)))
    · exact Or.inr ⟨0, hi⟩
    · exact Or.inr ⟨1, hi⟩
    · exact Or.inr ⟨2, hi⟩
    · exact Or.inr ⟨3, hi⟩
  · rintro (h | ⟨i, hi⟩)
    · rcases h with h | h | h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
      · exact ⟨3, h.symm⟩
    · fin_cases i
      · exact ⟨4, hi⟩
      · exact ⟨5, hi⟩
      · exact ⟨6, hi⟩
      · exact ⟨7, hi⟩

private theorem arcData_fragments_in_range (f : Frame) (j : Slot) :
    ((arcData f).2 j).1 ∈ range (arcData f).1 ∧
      ((arcData f).2 j).2 ∈ range (arcData f).1 := by
  let s := bisect f
  let E := PhysicalArcTrial.endpoint s.span s.fraction (tape f) (replies f)
  let r := PhysicalArcTrial.lifts s.fraction (tape f)
  let p := range (arcData f).1
  have he (i : Slot) : E i ∈ p := by
    change _ ∈ range (arcData f).1
    rw [range_arcData]
    exact Or.inr (mem_range_self i)
  have hleft : s.span.1 ∈ p := ⟨2,rfl⟩
  have hright : s.span.2 ∈ p := ⟨3,rfl⟩
  have h (i k : Slot) : let K := PhysicalArcTrial.arcParts s.span (r i) (r k) (E i) (E k)
    K.1.1 ∈ p ∧ K.1.2 ∈ p ∧ K.2.1 ∈ p ∧ K.2.2 ∈ p := by
    dsimp only [PhysicalArcTrial.arcParts]
    split
    · exact ⟨he i, hright, hleft, he k⟩
    · exact ⟨he i, he k, hleft, hleft⟩
  fin_cases j
  · exact ⟨(h 0 1).1, (h 0 1).2.1⟩
  · exact ⟨(h 0 1).2.2.1, (h 0 1).2.2.2⟩
  · exact ⟨(h 2 3).1, (h 2 3).2.1⟩
  · exact ⟨(h 2 3).2.2.1, (h 2 3).2.2.2⟩

def TrialSuccess (profile : Profile 2) (l : Live) : Prop :=
  let f := l.1.2
  let s := bisect f
  l.1.1 = 17 ∧
  PhysicalArcTrial.LegalReplies profile (small f) s.span s.smallMass s.fraction (tape f) (replies f) ∧
  PhysicalArcTrial.Observations profile (large f) (requestEval f).2 (masses f) ∧
  accept s.fraction s.largeMass (requestEval f).2 (masses f) ∧
  ∀ i q, PhysicalArcTrial.cutRequest (small f) s.span s.smallMass s.fraction (tape f) i = .inl q →
    l.2.1.HasCut (replies f i)

private def Matched (base out : Live) (k : ℕ) : Prop :=
  out.1.2.1 = base.1.2.1 ∧ bisect out.1.2 = bisect base.1.2 ∧
  out.2.2.2 = base.2.2.2 + 4*k ∧ out.2.2.1.1 = base.2.2.1.1 + 8*k ∧
  ∀ x, base.2.1.HasCut x → out.2.1.HasCut x

private theorem matched_zero (base : Live) : Matched base base 0 :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩

private theorem matched_succ {base l out : Live} {k : ℕ} (h : Matched base l k)
    (hctx : out.1.2.1 = l.1.2.1) (hB : bisect out.1.2 = bisect l.1.2)
    (hd : out.2.2.2 = l.2.2.2 + 4) (hn : out.2.2.1.1 = l.2.2.1.1 + 8)
    (hp : ∀ x, l.2.1.HasCut x → out.2.1.HasCut x) :
    Matched base out (k + 1) := by
  obtain ⟨hc, hm, hdn, hnn, hp'⟩ := h
  exact ⟨hctx.trans hc, hB.trans hm, by omega, by omega, fun x hx => hp x (hp' x hx)⟩

private theorem block_seedTail (d k : ℕ) (seed : Seed) :
    WeightedTwoRetry.block (4*k) (FairDivision.Cake.Replay.seedTail d seed) =
      WeightedTwoRetry.block (d + 4*k) seed := by
  funext i
  simp [WeightedTwoRetry.block, FairDivision.Cake.Replay.seedTail, Nat.add_assoc]

theorem retry_aligned (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (hp : policy.Legal profile) (seed : Seed) (base : Live) (hstart : base.1.1 = 5)
    (hs : Valid profile (small base.1.2) (large base.1.2) (bisect base.1.2))
    (hfrac : 1 / 4 ≤ (bisect base.1.2).fraction) (k : ℕ) :
    let s := bisect base.1.2
    let trial := attempt profile policy (small base.1.2) (large base.1.2) s
    let tail := FairDivision.Cake.Replay.seedTail base.2.2.2 seed
    let observed := WeightedTwoRetry.replay trial base.2.2.1 tail
    let active := fun j => tail ∈ WeightedTwoRetry.reaches trial base.2.2.1 j
    (∃ l : Live, run render profile policy seed (.inl base) (12*k) = .inl l ∧
      l.1.1 = 5 ∧ observed k = .inr l.2.2.1 ∧ Matched base l k ∧ ∀ j < k, active j) ∨
    (observed k = .inl () ∧ ∃ j < k, ∃ l : Live,
      run render profile policy seed (.inl base) (12*(j+1)) = .inl l ∧
      TrialSuccess profile l ∧ Matched base l (j+1) ∧ ∀ i ≤ j, active i) := by
  classical
  dsimp only
  let s := bisect base.1.2
  let trial := attempt profile policy (small base.1.2) (large base.1.2) s
  let tail := FairDivision.Cake.Replay.seedTail base.2.2.2 seed
  let observed := WeightedTwoRetry.replay trial base.2.2.1 tail
  induction k with
  | zero =>
    left
    exact ⟨base, rfl, hstart, rfl, matched_zero base, by intros; omega⟩
  | succ k ih =>
    rcases ih with ⟨l, hrun, htag, ho, hmatch, hprior⟩ |
      ⟨hsink, j, hj, l, hrun, hdone, hmatch, hprior⟩
    · obtain ⟨out, hbatch, hctx, hB, hu, hrep, hmass, hlog, hd, hpres, hcuts, htag', haccept⟩ :=
        full_trial render profile policy seed l htag
      have hd₀ : l.2.2.2 = base.2.2.2 + 4*k := hmatch.2.2.1
      let u := WeightedTwoRetry.block (4*k) tail
      have hblock : WeightedTwoRetry.block l.2.2.2 seed = u := by
        rw [hd₀]
        exact (block_seedTail _ _ _).symm
      let z : WeightedTwoTrial.CutInput :=
        (small base.1.2, s.span, s.smallMass, s.fraction, u)
      let obs := WeightedTwoTrial.run profile policy l.2.2.1 (large base.1.2) z
      have hsmall : small l.1.2 = small base.1.2 := congrArg (fun c : Context => c.2.1) hmatch.1
      have hlarge : large l.1.2 = large base.1.2 := congrArg (fun c : Context => c.2.2) hmatch.1
      simp only [hsmall, hlarge, hmatch.2.1, hblock] at hrep hmass hlog hcuts haccept
      have hnext : run render profile policy seed (.inl base) (12*(k+1)) = .inl out := by
        rw [Nat.mul_succ, run_add, hrun, hbatch]
      have hn : out.2.2.1.1 = l.2.2.1.1 + 8 := by
        rw [hlog]
        exact WeightedTwoTrial.run_length profile policy l.2.2.1 (large base.1.2) z
      have hnextmatch := matched_succ hmatch hctx hB hd hn hpres
      have hactive : tail ∈ WeightedTwoRetry.reaches trial base.2.2.1 k := by
        change observed k ∈ WeightedTwoRetry.active
        change observed k = Sum.inr l.2.2.1 at ho
        rw [ho]
        exact ⟨_, rfl⟩
      let S := accept s.fraction s.largeMass (fragments s.span s.fraction u obs.2.1) obs.2.2
      have ht : out.1.1 = 17 ↔ S := haccept
      have hstep : observed (k+1) = if S then Sum.inl () else Sum.inr obs.1 := by
        change observed k = Sum.inr l.2.2.1 at ho
        change WeightedTwoRetry.step trial u (observed k) = _
        rw [ho]
        rfl
      by_cases hok : S
      · right
        refine ⟨by simpa [hok] using hstep, k, by omega, out, hnext, ?_, hnextmatch, ?_⟩
        · have hC : out.1.2.1 = base.1.2.1 := hctx.trans hmatch.1
          have hs' : bisect out.1.2 = s := hB.trans hmatch.2.1
          have he : requestEval out.1.2 = (large base.1.2, fragments s.span s.fraction u obs.2.1) := by
            unfold requestEval large
            rw [hC, hs', hu, hblock, hrep]
          have hL := WeightedTwoTrial.run_replies profile policy hp l.2.2.1 (large base.1.2) z
            hs.2.2.2.2.1 hs.2.1 ⟨hfrac, hs.2.2.2.1⟩
          have hO := WeightedTwoTrial.run_observations profile policy l.2.2.1 (large base.1.2) z
          unfold TrialSuccess
          refine ⟨ht.2 hok, ?_, ?_, ?_, ?_⟩
          · unfold small
            rw [hC, hs', hu, hblock, hrep]
            exact hL
          · unfold large
            rw [hC, he, hmass]
            exact hO
          · rwa [hs', he, hmass]
          · rw [hrep]
            intro i q hq
            unfold small at hq
            rw [hC, hs', hu, hblock] at hq
            exact hcuts i q hq
        · intro i hi
          rcases lt_or_eq_of_le hi with hi | rfl
          · exact hprior i hi
          · exact hactive
      · left
        have htag5 := htag'.resolve_left (mt ht.1 hok)
        refine ⟨out, hnext, htag5, ?_, hnextmatch, ?_⟩
        · simpa [hok, hlog] using hstep
        · intro j hj
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | rfl
          · exact hprior j h'
          · exact hactive
    · right
      have hnext : observed (k+1) = Sum.inl () := by
        change observed k = Sum.inl () at hsink
        change WeightedTwoRetry.step trial _ (observed k) = Sum.inl ()
        rw [hsink]
        rfl
      exact ⟨hnext, j, by omega, l, hrun, hdone, hmatch, hprior⟩

private def Geometry (I : Interval) (h : History 2) (d : OfferData) : Prop :=
  (∀ p ∈ range d.1, p ∈ Icc I.1 I.2.1) ∧
  I.1 ∈ range d.1 ∧ I.2.1 ∈ range d.1 ∧
  (∀ j, (d.2 j).1 ∈ range d.1 ∧ (d.2 j).2 ∈ range d.1) ∧
  ∀ p ∈ range d.1, p = I.1 ∨ p = I.2.1 ∨ h.HasCut p

private theorem valid_of_geometry (swap : Bool) (l : Live)
    (hne : small l.1.2 ≠ large l.1.2)
    (hg : Geometry l.1.2.1.1 l.2.1 (offerData l.1.1 l.1.2)) :
    InputValid (rendererInput swap l.1) l.2.1 := by
  have he : (rendererInput swap l.1).2.1.1 ≠ (rendererInput swap l.1).2.1.2 := by
    cases swap
    · exact hne
    · exact hne.symm
  exact ⟨he, fun j => hg.1 _ (mem_range_self j), hg.2⟩

private theorem arcGeometry {profile : Profile 2} (l : Live)
    (hsv : Valid profile (small l.1.2) (large l.1.2) (bisect l.1.2))
    (hα : 1 / 4 ≤ (bisect l.1.2).fraction)
    (ha : anchored l.1.2.1.1 (bisect l.1.2).span l.2.1)
    (ht : TrialSuccess profile l) :
    Geometry l.1.2.1.1 l.2.1 (arcData l.1.2) := by
  let f := l.1.2
  let s := bisect f
  let I := f.1.1
  let u := tape f
  let r := replies f
  let E := PhysicalArcTrial.endpoint s.span s.fraction u r
  have hI : I.1 ≤ I.2.1 := ha.1.trans (hsv.1.le.trans ha.2.1)
  have hE (j : Slot) : E j ∈ Icc s.span.1 s.span.2 := by
    have hlegal := ht.2.1
    rw [hsv.2.2.2.2.1] at hlegal
    exact (PhysicalArcTrial.endpoint_prefix profile (small f) s.span hsv.1.le
      ⟨hα, hsv.2.2.2.1⟩ u (hsv.2.2.2.2.1 ▸ hsv.2.1) r hlegal j).1
  obtain ⟨_, hlegal, hobs, hacc, hcut⟩ := ht
  refine ⟨?_, ⟨0, rfl⟩, ⟨1, rfl⟩, arcData_fragments_in_range f, ?_⟩
  · intro p hp
    change p ∈ range (arcData f).1 at hp
    rw [range_arcData] at hp
    rcases hp with (rfl | rfl | rfl | rfl) | ⟨j, rfl⟩
    · exact ⟨le_rfl, hI⟩
    · exact ⟨hI, le_rfl⟩
    · exact ⟨ha.1, hsv.1.le.trans ha.2.1⟩
    · exact ⟨ha.1.trans hsv.1.le, ha.2.1⟩
    · exact ⟨ha.1.trans (hE j).1, (hE j).2.trans ha.2.1⟩
  · intro p hp
    change p ∈ range (arcData f).1 at hp
    rw [range_arcData] at hp
    rcases hp with (rfl | rfl | rfl | rfl) | ⟨j, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact ha.2.2.1.elim Or.inl (fun h => Or.inr (Or.inr h))
    · exact Or.inr ha.2.2.2
    · obtain he | ⟨k, q, hq, he⟩ := PhysicalArcTrial.endpoint_provenance (small f) s.span
        s.smallMass s.fraction u r j
      · rw [he]
        exact ha.2.2.1.elim Or.inl (fun h => Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (he.symm ▸ hcut k q hq))

theorem render_arc (swap : Bool) (profile : Profile 2) (l : Live)
    (hsv : Valid profile (small l.1.2) (large l.1.2) (bisect l.1.2))
    (hα : 1 / 4 ≤ (bisect l.1.2).fraction) (hne : small l.1.2 ≠ large l.1.2)
    (ha : anchored l.1.2.1.1 (bisect l.1.2).span l.2.1)
    (ht : TrialSuccess profile l) :
    let f := l.1.2
    let s := bisect f
    let I := f.1.1
    let D := render swap l.1
    CanonicalCuts.CanonicalOn I D ∧ D.1 ≤ 7 ∧ CutsRecorded I l.2.1 D ∧
      let A := if swap then large f else small f
      let B := if swap then small f else large f
      let μ := profile (small f)
      let ν := profile (large f)
      μ.measure.real (D.piece A) = s.fraction * s.smallMass ∧
      ν.eval I.1 I.2.1 - s.fraction * s.largeMass ≤ ν.measure.real (D.piece B) ∧
      μ.measure.real (D.piece B) = μ.eval I.1 I.2.1 - s.fraction * s.smallMass ∧
      ν.measure.real (D.piece A) ≤ s.fraction * s.largeMass := by
  dsimp only
  let f := l.1.2
  let s := bisect f
  let I := f.1.1
  let F := (requestEval f).2
  have hg := arcGeometry l hsv hα ha ht
  have hg' : Geometry I l.2.1 (offerData l.1.1 f) := by
    rw [offerData, ite_eq_left ht.1]
    exact hg
  let x := rendererInput swap l.1
  have hX : InputValid x l.2.1 := valid_of_geometry swap l hne hg'
  obtain ⟨hcan, h7, hcuts, hmass⟩ := rendered_masses x l.2.1 hX
  have hsmall : (profile (small f)).measure.real (PhysicalArcTrial.offer F) =
      s.fraction * s.smallMass := by
    have h := ht.2.1
    rw [hsv.2.2.2.2.1] at h
    rw [hsv.2.2.2.2.1]
    exact PhysicalArcTrial.offer_exact profile (small f) s.span hsv.1.le
      ⟨hα, hsv.2.2.2.1⟩ (tape f) (hsv.2.2.2.2.1 ▸ hsv.2.1) (replies f) h
  have hlarge : (profile (large f)).measure.real (PhysicalArcTrial.offer F) ≤
      s.fraction * s.largeMass := by
    have h := ht.2.1
    rw [hsv.2.2.2.2.1] at h
    have hac := ht.2.2.2.1
    rw [hsv.2.2.2.2.2] at hac ⊢
    exact PhysicalArcTrial.offer_other_le profile (small f) (large f) s.span hsv.1.le
      ⟨hα, hsv.2.2.2.1⟩ (tape f) (hsv.2.2.2.2.1 ▸ hsv.2.1) (replies f) h
      (masses f) ht.2.2.1 hac
  obtain ⟨hA, hB⟩ := hmass (profile (small f))
  obtain ⟨hC, hD⟩ := hmass (profile (large f))
  have hxF : x.2.2.2 = F := by
    change (offerData l.1.1 f).2 = F
    rw [offerData, ite_eq_left ht.1]
    rfl
  have hxA : x.2.1.1 = if swap then large f else small f := by cases swap <;> rfl
  have hxB : x.2.1.2 = if swap then small f else large f := by cases swap <;> rfl
  rw [hxF, hxA, hsmall] at hA
  rw [hxF, hxB, hsmall] at hB
  rw [hxF, hxA] at hC
  rw [hxF, hxB] at hD
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨hcan, h7, hcuts, hA, ?_, hB, hC.trans_le hlarge⟩
  exact hD.symm ▸ sub_le_sub_left hlarge _

theorem terminal_return (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (seed : Seed) (l : Live) (h : 17 ≤ l.1.1) :
    run render profile policy seed (.inl l) 1 =
      .inr (l.2.1, render l.1, l.2.2.1.1) := by
  simp [run, advance, action_terminal render l.1 h]

theorem returned_run (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (seed : Seed) (e : Exit) (t : ℕ) :
    run render profile policy seed (.inr e) t = .inr e := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih]; rfl

theorem terminal_count (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (seed : Seed) (l : Live) (h : 17 ≤ l.1.1) (t : ℕ) :
    (erase (run render profile policy seed (.inl l) t)).queryCount = l.2.2.1.1 := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [show t + 1 = 1 + t by omega, run_add, terminal_return _ _ _ _ _ h, returned_run]
    rfl

private theorem charge_bounds_prefix {trial : QueryHistory 2 × TrialSeed → Unit ⊕ QueryHistory 2}
    {start : QueryHistory 2} {seed : Seed} {k : ℕ}
    (h : ∀ j < k, seed ∈ WeightedTwoRetry.reaches trial start j) :
    ((8*k : ℕ) : ℝ≥0∞) ≤
      ∑' j, (WeightedTwoRetry.reaches trial start j).indicator (fun _ => (8 : ℝ≥0∞)) seed := by
  calc
    ((8*k : ℕ) : ℝ≥0∞) = ∑ _j ∈ Finset.range k, (8 : ℝ≥0∞) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ j ∈ Finset.range k, (WeightedTwoRetry.reaches trial start j).indicator
        (fun _ => (8 : ℝ≥0∞)) seed := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [indicator_of_mem (h j (Finset.mem_range.mp hj))]
    _ ≤ _ := ENNReal.sum_le_tsum (Finset.range k)

theorem retry_count_le (render : State → Division 2) (hrender : Measurable render)
    (profile : Profile 2) (policy : CutPolicy 2) (hp : policy.Legal profile)
    (seed : Seed) (base : Live) (hstart : base.1.1 = 5)
    (hs : Valid profile (small base.1.2) (large base.1.2) (bisect base.1.2))
    (hfrac : 1 / 4 ≤ (bisect base.1.2).fraction) (t : ℕ) :
    let s := bisect base.1.2
    let trial := attempt profile policy (small base.1.2) (large base.1.2) s
    let tail := FairDivision.Cake.Replay.seedTail base.2.2.2 seed
    ((erase (run render profile policy seed (.inl base) t)).queryCount : ℝ≥0∞) ≤
      (base.2.2.1.1 : ℝ≥0∞) +
      ∑' j, (WeightedTwoRetry.reaches trial base.2.2.1 j).indicator (fun _ => (8 : ℝ≥0∞)) tail := by
  dsimp only
  let k := t+1
  have hmono : Monotone (fun i =>
      (erase (run render profile policy seed (.inl base) i)).queryCount) := by
    intro i j hij
    let p := compile render hrender base.2.1.1 base.1
    have hh := FairDivision.Cake.Replay.monotone_queryCount_runFrom p profile policy seed
      (.running base.2.1 base.2.2.1 base.2.2.2) hij
    dsimp only [p] at hh
    rwa [erase_run_from_entry, erase_run_from_entry] at hh
  have hle := hmono (show t ≤ 12*k by dsimp [k]; omega)
  have hcast : ((erase (run render profile policy seed (.inl base) t)).queryCount : ℝ≥0∞) ≤
      ((erase (run render profile policy seed (.inl base) (12*k))).queryCount : ℝ≥0∞) := by
    exact_mod_cast hle
  refine hcast.trans ?_
  rcases retry_aligned render profile policy hp seed base hstart hs hfrac k with
    ⟨l, hrun, htag, hq, hmatch, hprior⟩ | ⟨hq, j, hj, l, hrun, hsuccess, hmatch, hprior⟩
  · rw [hrun]
    change (l.2.2.1.1 : ℝ≥0∞) ≤ _
    rw [hmatch.2.2.2.1, Nat.cast_add]
    exact add_le_add_right (charge_bounds_prefix hprior) _
  · have hl : 12*(j+1) ≤ 12*k := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
    have hcount := terminal_count render profile policy seed l
      (by rw [hsuccess.1]) (12*k - 12*(j+1))
    rw [← Nat.add_sub_of_le hl, run_add, hrun, hcount, hmatch.2.2.2.1, Nat.cast_add]
    exact add_le_add_right (charge_bounds_prefix (fun i hi => hprior i (Nat.le_of_lt_succ hi))) _

theorem retry_terminates (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (hp : policy.Legal profile) (base : Live) (hstart : base.1.1 = 5) (hcursor : base.2.2.2 = 0)
    (hs : Valid profile (small base.1.2) (large base.1.2) (bisect base.1.2))
    (hlarge : 0 < (bisect base.1.2).largeMass)
    (hfrac : 1 / 4 ≤ (bisect base.1.2).fraction) :
    ∀ᵐ seed ∂seedLaw, ∃ j l, run render profile policy seed (.inl base) (12*(j+1)) = .inl l ∧
      TrialSuccess profile l ∧ Matched base l (j+1) ∧
      run render profile policy seed (.inl base) (12*(j+1)+1) =
        .inr (l.2.1, render l.1, l.2.2.1.1) := by
  have hstop := (retries_spec hp hs hlarge hfrac base.2.2.1).1
  filter_upwards [hstop] with seed h
  obtain ⟨k, hk⟩ := h
  rcases retry_aligned render profile policy hp seed base hstart hs hfrac k with
    ⟨l, hrun, htag, hq, hmatch, hprior⟩ | ⟨hq, j, hj, l, hrun, hsuccess, hmatch, hprior⟩
  · have he : FairDivision.Cake.Replay.seedTail base.2.2.2 seed = seed := by
      rw [hcursor]
      funext i
      simp [FairDivision.Cake.Replay.seedTail]
    rw [he, hk] at hq
    contradiction
  · exact ⟨j, l, hrun, hsuccess, hmatch, by
      rw [run_add, hrun, terminal_return _ _ _ _ _ (by rw [hsuccess.1])]⟩

private theorem prefixGeometry (l : Live)
    (ha : anchored l.1.2.1.1 (bisect l.1.2).span l.2.1)
    (hl : (bisect l.1.2).span.1 ≤ mark l.1.2)
    (hr : mark l.1.2 ≤ (bisect l.1.2).span.2)
    (hc : l.2.1.HasCut (mark l.1.2)) :
    Geometry l.1.2.1.1 l.2.1 (prefixData l.1.2) := by
  have hI := ha.1.trans (hl.trans (hr.trans ha.2.1))
  have hleft : (bisect l.1.2).span.1 ∈ range (prefixData l.1.2).1 := ⟨2,rfl⟩
  have hmark : mark l.1.2 ∈ range (prefixData l.1.2).1 := ⟨3,rfl⟩
  refine ⟨?_, ⟨0,rfl⟩, ⟨1,rfl⟩, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact ⟨le_rfl, hI⟩
    · exact ⟨hI, le_rfl⟩
    · exact ⟨ha.1, hl.trans (hr.trans ha.2.1)⟩
    · exact ⟨ha.1.trans hl, hr.trans ha.2.1⟩
    all_goals exact ⟨le_rfl,hI⟩
  · intro j
    fin_cases j
    · exact ⟨hleft,hmark⟩
    all_goals exact ⟨hleft,hleft⟩
  · rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact ha.2.2.1.elim Or.inl (fun h => Or.inr (Or.inr h))
    · exact Or.inr (Or.inr hc)
    all_goals exact Or.inl rfl

private theorem degenerateGeometry (l : Live) (entire : Bool)
    (hI : l.1.2.1.1.1 ≤ l.1.2.1.1.2.1) :
    Geometry l.1.2.1.1 l.2.1 (zeroData entire l.1.2) := by
  have hleft : l.1.2.1.1.1 ∈ range (zeroData entire l.1.2).1 := ⟨0,rfl⟩
  have hright : l.1.2.1.1.2.1 ∈ range (zeroData entire l.1.2).1 := ⟨1,rfl⟩
  refine ⟨?_, hleft, hright, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact ⟨le_rfl,hI⟩
    · exact ⟨hI,le_rfl⟩
    all_goals exact ⟨le_rfl,hI⟩
  · intro j
    fin_cases j
    · cases entire
      · exact ⟨hleft,hleft⟩
      · exact ⟨hleft,hright⟩
    all_goals exact ⟨hleft,hleft⟩
  · rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    all_goals exact Or.inl rfl

theorem prefix_input_valid (swap : Bool) (l : Live) (htag : l.1.1 = 18)
    (hne : small l.1.2 ≠ large l.1.2)
    (ha : anchored l.1.2.1.1 (bisect l.1.2).span l.2.1)
    (hl : (bisect l.1.2).span.1 ≤ mark l.1.2)
    (hr : mark l.1.2 ≤ (bisect l.1.2).span.2)
    (hc : l.2.1.HasCut (mark l.1.2)) :
    InputValid (rendererInput swap l.1) l.2.1 ∧
      PhysicalArcTrial.offer (rendererInput swap l.1).2.2.2 =
        Ico (bisect l.1.2).span.1 (mark l.1.2) := by
  have hg := prefixGeometry l ha hl hr hc
  have he : offerData l.1.1 l.1.2 = prefixData l.1.2 := by
    rw [htag]
    rfl
  refine ⟨valid_of_geometry swap l hne (he.symm ▸ hg), ?_⟩
  change PhysicalArcTrial.offer (offerData l.1.1 l.1.2).2 = _
  rw [he]
  exact offer_singleFragment _ _

theorem zero_input_valid (swap : Bool) (l : Live) (htag : l.1.1 = 19 ∨ l.1.1 = 20)
    (hne : small l.1.2 ≠ large l.1.2) (hI : l.1.2.1.1.1 ≤ l.1.2.1.1.2.1) :
    InputValid (rendererInput swap l.1) l.2.1 ∧
      PhysicalArcTrial.offer (rendererInput swap l.1).2.2.2 =
        if l.1.1 = 19 then Ico l.1.2.1.1.1 l.1.2.1.1.2.1 else ∅ := by
  have hh : l.1.1 ≠ 17 ∧ l.1.1 ≠ 18 := by omega
  have he : offerData l.1.1 l.1.2 = zeroData (l.1.1 = 19) l.1.2 := by
    rw [offerData, ite_eq_right hh.1, ite_eq_right hh.2]
  refine ⟨valid_of_geometry swap l hne (he.symm ▸ degenerateGeometry l _ hI), ?_⟩
  change PhysicalArcTrial.offer (offerData l.1.1 l.1.2).2 = _
  rcases htag with h | h
  · rw [he, h]
    exact offer_singleFragment _ _
  · rw [he, h]
    simp only [show (20 : ℕ) ≠ 19 by decide, decide_false, ite_false]
    rw [show (zeroData false l.1.2).2 = oneFragment l.1.2.1.1.1 l.1.2.1.1.1 from rfl,
      offer_singleFragment, Ico_self]

theorem final_tick (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (hp : policy.Legal profile) (l : Live)
    (htag : l.1.1 = 4) (hz : (bisect l.1.2).largeMass = 0)
    (hv : Valid profile (small l.1.2) (large l.1.2) (bisect l.1.2)) :
    let q := finalCut (small l.1.2) (bisect l.1.2)
    let out := cutStep policy l q
    q.Feasible profile ∧ (∀ seed, run render profile policy seed (.inl l) 1 = .inl out) ∧
      out.1.1 = 18 ∧ out.1.2.1 = l.1.2.1 ∧ bisect out.1.2 = bisect l.1.2 ∧
      out.2.2.1.1 = l.2.2.1.1 + 1 ∧ out.2.2.2 = l.2.2.2 ∧
      ((bisect out.1.2).span.1 < mark out.1.2 ∧ mark out.1.2 < (bisect out.1.2).span.2) ∧
      (profile (small out.1.2)).eval (bisect out.1.2).span.1 (mark out.1.2) =
        (bisect out.1.2).fraction * (bisect out.1.2).smallMass ∧
      (profile (large out.1.2)).eval (bisect out.1.2).span.1 (mark out.1.2) = 0 ∧
      out.2.1.HasCut (mark out.1.2) ∧ ∀ x, l.2.1.HasCut x → out.2.1.HasCut x := by
  rcases l with ⟨⟨tag,f⟩,h,tr,d⟩
  change tag=4 at htag
  subst tag
  let q := finalCut (small f) (bisect f)
  let y := policy.reply (tr,q)
  obtain ⟨hf, he⟩ := finalCut_spec hv hz
  obtain ⟨hl, hr, hM, hN⟩ := he y (hp tr q hf)
  exact ⟨hf, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, ⟨hl,hr⟩, hM, hN,
    hasCut_last h q y, fun _ hx => hasCut_push hx _⟩

private theorem terminal_steps_legal (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (seed : Seed) (l : Live) (ht : 17 ≤ l.1.1) (t : ℕ) :
    stepLegal render profile (run render profile policy seed (.inl l) t) := by
  cases t with
  | zero => simp [run, stepLegal, action_terminal render l.1 ht]
  | succ t =>
    rw [show t + 1 = 1 + t by omega, run_add, terminal_return _ _ _ _ _ ht, returned_run]
    trivial

theorem trial_steps_legal (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (seed : Seed) (l : Live) (htag : l.1.1 = 5)
    (hs : Valid profile (small l.1.2) (large l.1.2) (bisect l.1.2))
    (hfrac : 1 / 4 ≤ (bisect l.1.2).fraction) (t : ℕ) (ht : t < 12) :
    stepLegal render profile (run render profile policy seed (.inl l) t) := by
  by_cases hdraw : t < 4
  · rcases l with ⟨⟨j,f⟩,h,tr,d⟩
    change j = 5 at htag
    subst j
    interval_cases t <;> trivial
  let l₁ := drawFour seed l
  obtain ⟨hd, hphase, hctx, hB, hu, hrep, hlog, hcursor, hprev⟩ :=
    draw_four render profile policy seed l htag
  have hzero : replies l₁.1.2 = fun _ => (bisect l₁.1.2).span.1 := by rw [hB]; exact hrep
  by_cases hcut : t < 8
  · let k := t-4
    have hk : k < 4 := by dsimp [k]; omega
    let i : Slot := ⟨k,hk⟩
    obtain ⟨out, hrun, hout, hc, hb, htape, hcut, hsource, hpres, hrecord⟩ :=
      cut_prefix render profile policy seed l₁ hphase hzero k hk.le
    rw [show t = 4+k by dsimp [k]; omega, run_add, hd, hrun]
    have ha := cut_action_at render out.1 i hout
    simp only [stepLegal, ha]
    have hm : bisect out.1.2 = bisect l.1.2 := hb.trans hB
    have hc' : out.1.2.1 = l.1.2.1 := hc.trans hctx
    suffices hlegal : match WeightedTwoTrial.cutAction (requestCut out.1.2) i with
        | .inl q => q.2.1 ≤ q.2.2
        | .inr q => q.Feasible profile by
      rcases hq : WeightedTwoTrial.cutAction (requestCut out.1.2) i with q | q <;>
        simp only [hq] at hlegal <;> exact hlegal
    apply WeightedTwoTrial.cutAction_legal
    · change (bisect out.1.2).smallMass =
        (profile (small out.1.2)).eval (bisect out.1.2).span.1 (bisect out.1.2).span.2
      unfold small
      rw [hm, hc']
      exact hs.2.2.2.2.1
    · change 0 < (bisect out.1.2).smallMass
      rw [hm]
      exact hs.2.1
    · change (bisect out.1.2).fraction ∈ Icc (1/4) (1/2)
      rw [hm]
      exact ⟨hfrac, hs.2.2.2.1⟩
  · let k := t-8
    have hk : k < 4 := by dsimp [k]; omega
    obtain ⟨out, hrun, hout, _⟩ := cut_prefix render profile policy seed l₁ hphase hzero 4 (by decide)
    rw [show t = 4+(4+k) by dsimp [k]; omega, run_add, hd, run_add, hrun]
    rcases out with ⟨⟨j,f⟩,h,tr,d⟩
    change j = 13 at hout
    subst j
    interval_cases k <;> apply WeightedTwoTrial.evalAction_legal

theorem retry_steps_legal (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (hp : policy.Legal profile) (seed : Seed) (base : Live)
    (hstart : base.1.1 = 5)
    (hs : Valid profile (small base.1.2) (large base.1.2) (bisect base.1.2))
    (hfrac : 1 / 4 ≤ (bisect base.1.2).fraction) (t : ℕ) :
    stepLegal render profile (run render profile policy seed (.inl base) t) := by
  let k := t / 12
  have ht : 12*k + t % 12 = t := by dsimp [k]; omega
  rcases retry_aligned render profile policy hp seed base hstart hs hfrac k with
    ⟨l, hrun, htag, hq, hmatch, hprior⟩ | ⟨hq, j, hj, l, hrun, hsuc, hmatch, hprior⟩
  · rw [← ht, run_add, hrun]
    apply trial_steps_legal render profile policy seed l htag _ _ (t%12) (by omega)
    · unfold small large
      rw [hmatch.1, hmatch.2.1]
      exact hs
    · rwa [hmatch.2.1]
  · have hle : 12*(j+1) ≤ t := by dsimp [k] at hj; omega
    rw [← Nat.add_sub_of_le hle, run_add, hrun]
    exact terminal_steps_legal render profile policy seed l (by rw [hsuc.1]) _

def Prepared (profile : Profile 2) (I : Interval) (a b : Agent 2) (α : ℝ) (l : Live) : Prop :=
  let s := bisect l.1.2
  (l.1.1 = 20 ∧ (profile a).eval I.1 I.2.1 = 0) ∨
  (l.1.1 = 19 ∧ (profile b).eval I.1 I.2.1 = 0) ∨
  (ready l ∧ Valid profile a b s ∧ anchored I s.span l.2.1 ∧
    s.fraction * s.smallMass = α * (profile a).eval I.1 I.2.1 ∧
    s.fraction * s.largeMass ≤ α * (profile b).eval I.1 I.2.1)

/-- Exactly two measurements precede a deterministic sequence of paid bisection pairs. -/
theorem prepare (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (hp : policy.Legal profile) (I : Interval) (hI : I.1 < I.2.1) (a b : Agent 2) (α : ℝ)
    (hα : 0 < α ∧ α ≤ 1 / 2) (h : History 2) (tr : QueryHistory 2) (d : ℕ) :
    let base : Live := (initial I a b α, h, tr, d)
    ∃ (j : ℕ) (l : Live), (j : ℝ) * Real.log 2 ≤ Real.log (1/α) ∧
      (∀ seed, run render profile policy seed (.inl base) (2+2*j) = .inl l) ∧
      (∀ seed t, t < 2+2*j → stepLegal render profile (run render profile policy seed (.inl base) t)) ∧
      l.1.2.1 = (I,a,b) ∧ l.2.2.1.1 = tr.1 + (2+2*j) ∧ l.2.2.2 = d ∧
      Prepared profile I a b α l := by
  dsimp only
  let base : Live := (initial I a b α, h, tr, d)
  let qa : EvalQuery 2 := (a, I.1, I.2.1)
  let qb : EvalQuery 2 := (b, I.1, I.2.1)
  let l₀ := evalStep profile (evalStep profile base qa) qb
  obtain ⟨hr, hc, hs, hphase, hcount, hcursor⟩ := initial_evals render profile policy I a b α h tr d
  change (∀ seed, run render profile policy seed (.inl base) 2 = .inl l₀) at hr
  change l₀.1.2.1 = (I,a,b) at hc
  change bisect l₀.1.2 = _ at hs
  change l₀.1.1 = measuredPhase (bisect l₀.1.2) at hphase
  change l₀.2.2.1.1 = tr.1+2 at hcount
  change l₀.2.2.2 = d at hcursor
  have hlegal (seed : Seed) (t : ℕ) (ht : t < 2) :
      stepLegal render profile (run render profile policy seed (.inl base) t) := by
    interval_cases t <;> exact hI.le
  have hm : (bisect l₀.1.2).smallMass = (profile a).eval I.1 I.2.1 := congrArg BisectState.smallMass hs
  have hn : (bisect l₀.1.2).largeMass = (profile b).eval I.1 I.2.1 := congrArg BisectState.largeMass hs
  have hf : (bisect l₀.1.2).fraction = α := congrArg BisectState.fraction hs
  have hlogs : 0 ≤ Real.log (1/α) := Real.log_nonneg ((le_div_iff₀ hα.1).2 (by linarith [hα.2]))
  by_cases hm₀ : (bisect l₀.1.2).smallMass ≤ 0
  · refine ⟨0, l₀, by simpa using hlogs, hr, hlegal, hc, hcount, hcursor, Or.inl ⟨?_, ?_⟩⟩
    · simpa only [measuredPhase, ite_eq_left hm₀] using hphase
    · exact le_antisymm (hm ▸ hm₀) measureReal_nonneg
  by_cases hn₀ : (bisect l₀.1.2).largeMass ≤ 0
  · refine ⟨0, l₀, by simpa using hlogs, hr, hlegal, hc, hcount, hcursor,
      Or.inr (Or.inl ⟨?_, ?_⟩)⟩
    · simpa only [measuredPhase, ite_eq_right hm₀, ite_eq_left hn₀] using hphase
    · exact le_antisymm (hn ▸ hn₀) measureReal_nonneg
  have hctx : small l₀.1.2 = a ∧ large l₀.1.2 = b := by
    unfold small large
    rw [hc]
    exact ⟨rfl,rfl⟩
  have hv : Valid profile (small l₀.1.2) (large l₀.1.2) (bisect l₀.1.2) := by
    rw [hctx.1,hctx.2,hs]
    exact ⟨hI, hm ▸ (lt_of_not_ge hm₀), hα.1, hα.2, rfl,rfl⟩
  have ha : anchored l₀.1.2.1.1 (bisect l₀.1.2).span l₀.2.1 := by
    rw [hc,hs]
    exact ⟨le_rfl,le_rfl,Or.inl rfl,Or.inl rfl⟩
  obtain ⟨k, _, hlim, hk⟩ := bisectionAccounting α hα
  obtain ⟨j,hj,l, hrun, hctx', hready, hq, hd, hv', hM, hN, ha', hbefore⟩ :=
    bisect_until_ready render profile policy hp k l₀ hv
      (by simpa only [measuredPhase, ite_eq_right hm₀, ite_eq_right hn₀] using hphase)
      (by rw [hf]; exact hlim.1) ha
  refine ⟨j,l, ?_, ?_, ?_, hctx'.trans hc, by omega, hd.trans hcursor, Or.inr (Or.inr ?_)⟩
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (Real.log_pos (by norm_num)).le).trans hk
  · intro seed
    rw [run_add, hr, hrun]
  · intro seed t ht
    by_cases hcases : t<2
    · exact hlegal seed t hcases
    · rw [show t=2+(t-2) by omega, run_add, hr]
      apply hbefore
      omega
  · rw [hctx', hc] at ha'
    rw [hm,hf] at hM
    rw [hn,hf] at hN
    have hlabels : small l.1.2 = a ∧ large l.1.2 = b := by
      unfold small large
      rw [hctx', hc]
      exact ⟨rfl,rfl⟩
    rw [hlabels.1,hlabels.2] at hv'
    exact ⟨hready,hv',ha',hM,hN⟩

def GoodOutcome (swap : Bool) (profile : Profile 2) (I : Interval)
    (a b : Agent 2) (α : ℝ) (e : Exit) : Prop :=
  let D := e.2.1
  CanonicalCuts.CanonicalOn I D ∧ D.1 ≤ 7 ∧ CutsRecorded I e.1 D ∧
    if swap then
      (profile a).measure.real (D.piece a) ≤ (1-α) * (profile a).eval I.1 I.2.1 ∧
      (profile b).measure.real (D.piece b) ≤ α * (profile b).eval I.1 I.2.1
    else
      α * (profile a).eval I.1 I.2.1 ≤ (profile a).measure.real (D.piece a) ∧
      (1-α) * (profile b).eval I.1 I.2.1 ≤ (profile b).measure.real (D.piece b)

private theorem render_from_offer (swap : Bool) (profile : Profile 2) (I : Interval)
    (a b : Agent 2) (α : ℝ) (l : Live) (hc : l.1.2.1 = (I,a,b))
    (hValid : InputValid (rendererInput swap l.1) l.2.1)
    (hA : α * (profile a).eval I.1 I.2.1 ≤
      (profile a).measure.real (PhysicalArcTrial.offer (rendererInput swap l.1).2.2.2))
    (hB : (profile b).measure.real (PhysicalArcTrial.offer (rendererInput swap l.1).2.2.2) ≤
      α * (profile b).eval I.1 I.2.1) :
    GoodOutcome swap profile I a b α (l.2.1, render swap l.1, l.2.2.1.1) := by
  let x := rendererInput swap l.1
  have hI : x.1 = I := congrArg Prod.fst hc
  have hs : small l.1.2 = a := congrArg (fun z : Context => z.2.1) hc
  have hl : large l.1.2 = b := congrArg (fun z : Context => z.2.2) hc
  obtain ⟨hcan,hcount,hcut,hm⟩ := rendered_masses x l.2.1 hValid
  rw [hI] at hcan hcut
  obtain ⟨hma,hmb⟩ := hm (profile a)
  obtain ⟨hmc,hmd⟩ := hm (profile b)
  refine ⟨hcan,hcount,hcut,?_⟩
  cases swap
  · have hxa : x.2.1.1 = a := hs
    have hxb : x.2.1.2 = b := hl
    rw [hxa] at hma
    rw [hI,hxb] at hmd
    exact ⟨hA.trans_eq hma.symm, by change _ ≤ (profile b).measure.real ((WeightedTwoRender.renderCake x).piece b); rw [hmd]; linarith⟩
  · have hxa : x.2.1.1 = b := hl
    have hxb : x.2.1.2 = a := hs
    rw [hxa] at hmc
    rw [hI,hxb] at hmb
    exact ⟨by change (profile a).measure.real ((WeightedTwoRender.renderCake x).piece a) ≤ _; rw [hmb]; linarith,
      hmc.trans_le hB⟩

theorem returned_at_le (render : State → Division 2) (profile : Profile 2) (policy : CutPolicy 2)
    (seed : Seed) (r : Replay) (e : Exit) {t u : ℕ} (hle : t ≤ u)
    (h : run render profile policy seed r t = .inr e) :
    run render profile policy seed r u = .inr e := by
  rw [← Nat.add_sub_of_le hle, run_add, h, returned_run]

theorem returned_from_terminal (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (seed : Seed) (l : Live) (htag : 17 ≤ l.1.1)
    (t : ℕ) (e : Exit) (he : run render profile policy seed (.inl l) t = .inr e) :
    e = (l.2.1, render l.1, l.2.2.1.1) := by
  cases t with
  | zero => cases he
  | succ t =>
    have h := returned_at_le render profile policy seed (.inl l) _ (show 1 ≤ t+1 by omega)
      (terminal_return render profile policy seed l htag)
    rw [he] at h
    exact Sum.inr.inj h

theorem retry_return (render : State → Division 2) (profile : Profile 2)
    (policy : CutPolicy 2) (hp : policy.Legal profile) (seed : Seed) (base : Live)
    (hstart : base.1.1 = 5)
    (hs : Valid profile (small base.1.2) (large base.1.2) (bisect base.1.2))
    (hfrac : 1 / 4 ≤ (bisect base.1.2).fraction)
    (t : ℕ) (e : Exit) (he : run render profile policy seed (.inl base) t = .inr e) :
    ∃ j l, TrialSuccess profile l ∧ Matched base l (j+1) ∧ e = (l.2.1, render l.1, l.2.2.1.1) := by
  let k := t+1
  rcases retry_aligned render profile policy hp seed base hstart hs hfrac k with
    ⟨l, hrun, hphase, hq, hmatch, hprior⟩ | ⟨hq,j,hj,l,hrun,hok,hmatch,hprior⟩
  · have hb : t ≤ 12*k := by dsimp [k]; omega
    rw [returned_at_le render profile policy seed (.inl base) e hb he] at hrun
    cases hrun
  · have htime : 12*(j+1) < t := by
      by_contra! hnot
      rw [returned_at_le render profile policy seed (.inl base) e hnot he] at hrun
      cases hrun
    refine ⟨j,l,hok,hmatch,returned_from_terminal render profile policy seed l (by rw [hok.1])
      (t - 12*(j+1)) e ?_⟩
    rw [← Nat.add_sub_of_le htime.le, run_add, hrun] at he
    exact he

theorem good_zero (swap : Bool) (profile : Profile 2) (I : Interval) (hI : I.1 ≤ I.2.1)
    (a b : Agent 2) (hne : a ≠ b) (α : ℝ) (hα : 0 < α ∧ α ≤ 1 / 2) (l : Live)
    (hc : l.1.2.1 = (I,a,b))
    (hz : (l.1.1 = 20 ∧ (profile a).eval I.1 I.2.1 = 0) ∨
      (l.1.1 = 19 ∧ (profile b).eval I.1 I.2.1 = 0)) :
    GoodOutcome swap profile I a b α (l.2.1, render swap l.1, l.2.2.1.1) := by
  have hneq : small l.1.2 ≠ large l.1.2 := by unfold small large; rwa [hc]
  have hab : l.1.2.1.1.1 ≤ l.1.2.1.1.2.1 := by rwa [hc]
  obtain ⟨hv, he⟩ := zero_input_valid swap l
    (hz.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)) hneq hab
  apply render_from_offer swap profile I a b α l hc hv
  · rw [he,hc]
    rcases hz with ⟨ht,hm⟩ | ⟨ht,hm⟩
    · simp [ht, hm]
    · rw [ht, ite_eq_left rfl, measureReal_congr Ico_ae_eq_Icc]
      exact mul_le_of_le_one_left measureReal_nonneg (by linarith [hα.2])
  · rw [he,hc]
    rcases hz with ⟨ht,hm⟩ | ⟨ht,hm⟩
    · simp [ht]
      exact mul_nonneg hα.1.le measureReal_nonneg
    · rw [ht, ite_eq_left rfl, measureReal_congr Ico_ae_eq_Icc]
      change (profile b).eval I.1 I.2.1 ≤ α * (profile b).eval I.1 I.2.1
      rw [hm, mul_zero]

private theorem good_prefix (swap : Bool) (profile : Profile 2) (I : Interval)
    (a b : Agent 2) (hne : a ≠ b) (α : ℝ) (hα : 0 < α) (l : Live)
    (hc : l.1.2.1 = (I,a,b)) (htag : l.1.1 = 18)
    (ha : anchored I (bisect l.1.2).span l.2.1)
    (hL : (bisect l.1.2).span.1 ≤ mark l.1.2) (hR : mark l.1.2 ≤ (bisect l.1.2).span.2)
    (hcut : l.2.1.HasCut (mark l.1.2))
    (hM : (profile a).eval (bisect l.1.2).span.1 (mark l.1.2) =
      α * (profile a).eval I.1 I.2.1)
    (hN : (profile b).eval (bisect l.1.2).span.1 (mark l.1.2) = 0) :
    GoodOutcome swap profile I a b α (l.2.1, render swap l.1, l.2.2.1.1) := by
  have hneq : small l.1.2 ≠ large l.1.2 := by unfold small large; rwa [hc]
  have ha' : anchored l.1.2.1.1 (bisect l.1.2).span l.2.1 := by rwa [hc]
  obtain ⟨hv, he⟩ := prefix_input_valid swap l htag hneq ha' hL hR hcut
  apply render_from_offer swap profile I a b α l hc hv
  · rw [he, measureReal_congr Ico_ae_eq_Icc]
    exact hM.ge
  · rw [he, measureReal_congr Ico_ae_eq_Icc]
    change (profile b).eval (bisect l.1.2).span.1 (mark l.1.2) ≤ _
    rw [hN]
    exact mul_nonneg hα.le measureReal_nonneg

private theorem good_arc (swap : Bool) (profile : Profile 2) (I : Interval)
    (a b : Agent 2) (hne : a ≠ b) (α : ℝ) (l : Live) (hc : l.1.2.1 = (I,a,b))
    (hs : Valid profile a b (bisect l.1.2))
    (hfrac : 1/4 ≤ (bisect l.1.2).fraction)
    (ha : anchored I (bisect l.1.2).span l.2.1) (ht : TrialSuccess profile l)
    (hM : (bisect l.1.2).fraction * (bisect l.1.2).smallMass = α * (profile a).eval I.1 I.2.1)
    (hN : (bisect l.1.2).fraction * (bisect l.1.2).largeMass ≤ α * (profile b).eval I.1 I.2.1) :
    GoodOutcome swap profile I a b α (l.2.1, render swap l.1, l.2.2.1.1) := by
  have ha' : anchored l.1.2.1.1 (bisect l.1.2).span l.2.1 := by rwa [hc]
  have hlabels : small l.1.2 = a ∧ large l.1.2 = b := by
    unfold small large
    rw [hc]
    exact ⟨rfl,rfl⟩
  have hs' : Valid profile (small l.1.2) (large l.1.2) (bisect l.1.2) := by
    rwa [hlabels.1,hlabels.2]
  obtain ⟨hcan,h7,hcut,hA,hB,hC,hD⟩ := render_arc swap profile l hs' hfrac
    (by rwa [hlabels.1,hlabels.2]) ha' ht
  simp only [hlabels.1,hlabels.2,hc,Prod.fst] at hcan hcut hA hB hC hD
  refine ⟨hcan,h7,hcut,?_⟩
  cases swap
  · exact ⟨hM.symm.le.trans hA.ge, by
      have h : (profile b).eval I.1 I.2.1 - (bisect l.1.2).fraction * (bisect l.1.2).largeMass
        ≤ (profile b).measure.real ((render false l.1).piece b) := hB
      linarith⟩
  · refine ⟨?_, hD.trans hN⟩
    change (profile a).measure.real ((render true l.1).piece a) ≤ _
    rw [show (profile a).measure.real ((render true l.1).piece a) =
       (profile a).eval I.1 I.2.1 - (bisect l.1.2).fraction * (bisect l.1.2).smallMass from hC, hM]
    linarith

/-- The post-setup cost envelope is valid at every finite horizon, including
tapes whose trial sequence never accepts. -/
theorem after_prepare (swap : Bool) (profile : Profile 2) (policy : CutPolicy 2)
    (hp : policy.Legal profile) (I : Interval) (hI : I.1 < I.2.1) (a b : Agent 2)
    (hne : a ≠ b) (α : ℝ) (hα : 0 < α ∧ α ≤ 1/2) (l : Live)
    (hc : l.1.2.1 = (I,a,b)) (hd : l.2.2.2 = 0) (hs : Prepared profile I a b α l) :
    ∃ extra : Seed → ℝ≥0∞, (∫⁻ seed, extra seed ∂seedLaw) ≤ 9217 ∧
      (∀ seed t, stepLegal (render swap) profile
        (run (render swap) profile policy seed (.inl l) t)) ∧
      (∀ seed t e, run (render swap) profile policy seed (.inl l) t = .inr e →
        GoodOutcome swap profile I a b α e) ∧
      (∀ᵐ seed ∂seedLaw, ∃ t e, run (render swap) profile policy seed (.inl l) t = .inr e) ∧
      ∀ seed t, ((erase (run (render swap) profile policy seed (.inl l) t)).queryCount : ℝ≥0∞)
        ≤ (l.2.2.1.1 : ℝ≥0∞) + extra seed := by
  let R := render swap
  haveI : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance
  by_cases hz : (l.1.1 = 20 ∧ (profile a).eval I.1 I.2.1 = 0) ∨
      (l.1.1 = 19 ∧ (profile b).eval I.1 I.2.1 = 0)
  · have ht : 17 ≤ l.1.1 := hz.elim (fun h => by rw [h.1]; decide) (fun h => by rw [h.1]; decide)
    refine ⟨fun _ => 0, by simp, fun seed t => terminal_steps_legal R profile policy seed l ht t,
      ?_, ?_, ?_⟩
    · intro seed t e he
      rw [returned_from_terminal R profile policy seed l ht t e he]
      exact good_zero swap profile I hI.le a b hne α hα l hc hz
    · exact Filter.Eventually.of_forall fun seed => ⟨1,_,terminal_return R profile policy seed l ht⟩
    · intro seed t
      rw [terminal_count R profile policy seed l ht, add_zero]
  have hprep : ready l ∧ Valid profile a b (bisect l.1.2) ∧ anchored I (bisect l.1.2).span l.2.1 ∧
      (bisect l.1.2).fraction * (bisect l.1.2).smallMass = α * (profile a).eval I.1 I.2.1 ∧
      (bisect l.1.2).fraction * (bisect l.1.2).largeMass ≤ α * (profile b).eval I.1 I.2.1 := by
    rcases hs with h | h | h
    · exact False.elim (hz (Or.inl h))
    · exact False.elim (hz (Or.inr h))
    · exact h
  obtain ⟨hr,hv,ha,hM,hN⟩ := hprep
  have hs' : small l.1.2 = a ∧ large l.1.2 = b := by
    unfold small large
    rw [hc]
    exact ⟨rfl,rfl⟩
  have hv' : Valid profile (small l.1.2) (large l.1.2) (bisect l.1.2) := by
    rwa [hs'.1,hs'.2]
  rcases hr with ⟨htag,hzero⟩ | ⟨htag,hlarge,hfrac⟩
  · obtain ⟨hf,hrun,ht,hctx,hB,hcount,hd',hbnds,hsmall,hN',hmark,hpres⟩ :=
      final_tick R profile policy hp l htag hzero hv'
    let out := cutStep policy l (finalCut (small l.1.2) (bisect l.1.2))
    have hctx' : out.1.2.1 = (I,a,b) := hctx.trans hc
    have ht' : 17 ≤ out.1.1 := by change out.1.1 = 18 at ht; omega
    have hanchor : anchored I (bisect out.1.2).span out.2.1 := by
      rw [hB]
      exact ⟨ha.1,ha.2.1,ha.2.2.1.imp id (fun h => hpres _ h),
        ha.2.2.2.imp id (fun h => hpres _ h)⟩
    have hA : (profile a).eval (bisect out.1.2).span.1 (mark out.1.2) =
        α * (profile a).eval I.1 I.2.1 := by
      have howner : small out.1.2 = a := congrArg (fun f : Context => f.2.1) hctx'
      change (profile (small out.1.2)).eval (bisect out.1.2).span.1 (mark out.1.2) = _ at hsmall
      rw [howner,hB] at hsmall
      rw [hB]
      exact hsmall.trans hM
    have hB' : (profile b).eval (bisect out.1.2).span.1 (mark out.1.2) = 0 := by
      have howner : large out.1.2 = b := congrArg (fun f : Context => f.2.2) hctx'
      change (profile (large out.1.2)).eval (bisect out.1.2).span.1 (mark out.1.2) = 0 at hN'
      rwa [howner] at hN'
    have hgood := good_prefix swap profile I a b hne α hα.1 out hctx' ht hanchor
      hbnds.1.le hbnds.2.le hmark hA hB'
    refine ⟨fun _ => 1, by simp, ?_, ?_, ?_, ?_⟩
    · intro seed t
      cases t with
      | zero =>
        rcases l with ⟨⟨j,f⟩,h,tr,d⟩
        change j = 4 at htag
        subst j
        exact hf
      | succ t =>
        rw [show t + 1 = 1+t by omega, run_add, hrun]
        exact terminal_steps_legal R profile policy seed out ht' t
    · intro seed t e he
      cases t with
      | zero => cases he
      | succ t =>
        rw [show t+1 = 1+t by omega, run_add, hrun] at he
        rw [returned_from_terminal R profile policy seed out ht' t e he]
        exact hgood
    · exact Filter.Eventually.of_forall fun seed => ⟨2,_,by
        rw [show 2 = 1+1 by decide, run_add, hrun, terminal_return _ _ _ _ _ ht']⟩
    · intro seed t
      cases t with
      | zero => simp [run, erase, RunState.queryCount]
      | succ t =>
        rw [show t+1 = 1+t by omega, run_add, hrun, terminal_count _ _ _ _ _ ht', hcount, Nat.cast_add]
        norm_num
  · let trial := attempt profile policy (small l.1.2) (large l.1.2) (bisect l.1.2)
    let extra (seed : Seed) := ∑' j, (WeightedTwoRetry.reaches trial l.2.2.1 j).indicator
      (fun _ => (8 : ℝ≥0∞)) seed
    refine ⟨extra, (retries_spec hp hv' hlarge hfrac l.2.2.1).2.trans (by norm_num), ?_, ?_, ?_, ?_⟩
    · exact fun seed t => retry_steps_legal R profile policy hp seed l htag hv' hfrac t
    · intro seed t e he
      obtain ⟨j,out,htrial,hm,rfl⟩ := retry_return R profile policy hp seed l htag hv' hfrac t e he
      have hc' := hm.1.trans hc
      rw [← hm.2.1] at hv hfrac hM hN
      have ha' : anchored I (bisect out.1.2).span out.2.1 := by
        rw [hm.2.1]
        exact ⟨ha.1,ha.2.1,ha.2.2.1.imp id (fun h => hm.2.2.2.2 _ h),
          ha.2.2.2.imp id (fun h => hm.2.2.2.2 _ h)⟩
      exact good_arc swap profile I a b hne α out hc' hv hfrac ha' htrial hM hN
    · filter_upwards [retry_terminates R profile policy hp l htag hd hv' hlarge hfrac] with seed h
      obtain ⟨j,out,_,_,_,hret⟩ := h
      exact ⟨_,_,hret⟩
    · intro seed t
      have hcount := retry_count_le R (measurable_render swap) profile policy hp seed l htag hv' hfrac t
      have he : FairDivision.Cake.Replay.seedTail l.2.2.2 seed = seed := by
        rw [hd]
        funext i
        simp [FairDivision.Cake.Replay.seedTail]
      rwa [he] at hcount

def protocol (swap : Bool) (I : Interval) (a b : Agent 2) (α : ℝ) : Protocol 2 :=
  compile (render swap) (measurable_render swap) 0 (initial I a b α)

theorem measurable_protocol (swap : Bool) :
    Measurable (fun z : (Interval × Agent 2 × Agent 2 × ℝ) × History 2 =>
      (protocol swap z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2).next z.2) := by
  have hi : Measurable (fun z : (Interval × Agent 2 × Agent 2 × ℝ) × History 2 =>
      initial z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2) := measurable_initial.comp measurable_fst
  exact (measurable_compile _ (measurable_render swap)).comp
    ((measurable_const.prodMk hi).prodMk measurable_snd)

theorem protocol_run (swap : Bool) (profile : Profile 2) (policy : CutPolicy 2)
    (I : Interval) (a b : Agent 2) (α : ℝ) (seed : Seed) (t : ℕ) :
    (protocol swap I a b α).run profile policy seed t =
      erase (run (render swap) profile policy seed
        (.inl (initial I a b α, History.empty, QueryHistory.empty, 0)) t) :=
  erase_run_from_entry (render swap) (measurable_render swap) profile policy seed
    (initial I a b α) History.empty QueryHistory.empty 0 t

def PaidProgress (p : Protocol 2) (profile : Profile 2) : Prop :=
  ∀ policy : CutPolicy 2, policy.Legal profile → ∀ seed t h tr d,
    p.run profile policy seed t = .running h tr d →
    ∃ u ≤ 5, tr.1 < (p.run profile policy seed (t+u)).queryCount ∨
      ∃ hf D q, p.run profile policy seed (t+u) = .returned hf D q

theorem protocol_progress (swap : Bool) (profile : Profile 2) (I : Interval)
    (a b : Agent 2) (α : ℝ) : PaidProgress (protocol swap I a b α) profile := by
  intro policy _ seed t h tr d hr
  let l₀ : Live := (initial I a b α, History.empty, QueryHistory.empty, 0)
  rw [protocol_run] at hr
  change erase (run (render swap) profile policy seed (.inl l₀) t) = _ at hr
  rcases hw : run (render swap) profile policy seed (.inl l₀) t with l | exit
  · rw [hw] at hr
    have hq : l.2.2.1.1 = tr.1 := by
      change RunState.running l.2.1 l.2.2.1 l.2.2.2 = _ at hr
      injection hr with _ hh _
      exact congrArg Sigma.fst hh
    obtain ⟨u,hu,hstep⟩ := live_progress (render swap) profile policy seed l
    refine ⟨u,hu,?_⟩
    have hn : (protocol swap I a b α).run profile policy seed (t+u) =
        erase (run (render swap) profile policy seed (.inl l) u) := by
      rw [protocol_run, run_add, show run (render swap) profile policy seed
          (.inl (initial I a b α, History.empty, QueryHistory.empty, 0)) t =
          .inl l from hw]
    rw [hn, ← hq]
    exact hstep
  · rw [hw] at hr
    cases hr

/-- The protocol satisfies the scale-invariant expected cost bound and returns
only correct outputs under every legal policy. -/
theorem protocol_spec (swap : Bool) (I : Interval) (hI : I.1 < I.2.1)
    (a b : Agent 2) (hne : a ≠ b) (α : ℝ) (hα : 0 < α ∧ α ≤ 1/2)
    (profile : Profile 2) (policy : CutPolicy 2) (hp : policy.Legal profile) :
    let p := protocol swap I a b α
    p.Legal profile policy ∧
    (∀ seed t h D q, p.run profile policy seed t = .returned h D q →
      GoodOutcome swap profile I a b α (h,D,q)) ∧
    (∀ᵐ seed ∂seedLaw, ∃ t h D q, p.run profile policy seed t = .returned h D q) ∧
      p.expectedQueries profile policy ≤
        ENNReal.ofReal ((9219 + 2 / Real.log 2) * (1 + Real.log (1/α))) := by
  let p := protocol swap I a b α
  let R := render swap
  let entry := initial I a b α
  let base : Live := (entry, History.empty, QueryHistory.empty, 0)
  haveI : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance
  have hpRun (seed : Seed) (t : ℕ) : p.run profile policy seed t =
      erase (run R profile policy seed (.inl base) t) :=
    protocol_run swap profile policy I a b α seed t
  obtain ⟨j,l,hlogs,hr,hpre,hctx,hcnt,hd,hs⟩ :=
    prepare R profile policy hp I hI a b α hα History.empty QueryHistory.empty 0
  let T := 2+2*j
  have hT (seed : Seed) : run R profile policy seed (.inl base) T = .inl l := hr seed
  have hCount : l.2.2.1.1 = T := by simpa only [QueryHistory.empty, Nat.zero_add] using hcnt
  obtain ⟨extra,hextra,hpost,hgood,hstop,hcost⟩ :=
    after_prepare swap profile policy hp I hI a b hne α hα l hctx hd hs
  have htail (seed : Seed) (t : ℕ) (ht : T ≤ t) :
      run R profile policy seed (.inl base) t =
        run R profile policy seed (.inl l) (t-T) := by
    calc
      _ = run R profile policy seed (.inl base) (T + (t-T)) :=
        congrArg (run R profile policy seed (.inl base)) (Nat.add_sub_of_le ht).symm
      _ = _ := by rw [run_add, hT]
  have hstep (seed : Seed) (t : ℕ) : stepLegal R profile (run R profile policy seed (.inl base) t) := by
    by_cases ht : t < T
    · exact hpre seed t ht
    · rw [htail seed t (not_lt.mp ht)]
      exact hpost seed _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro seed t h tr d hrun
    rw [hpRun] at hrun
    have hagree := run_agrees R profile policy seed 0 entry (.inl base)
      (by exact ⟨Nat.zero_le _, Calls.scan_of_le receive 0 entry History.empty le_rfl⟩) t
    have hlegal := hstep seed t
    rcases he : run R profile policy seed (.inl base) t with u | e
    · rw [he] at hrun hagree hlegal
      change RunState.running u.2.1 u.2.2.1 u.2.2.2 = _ at hrun
      cases hrun
      have hf : p.next u.2.1 = action R u.1 := congrArg (action R) hagree.2
      rw [hf]
      rcases ha : action R u.1 with (q | q) | ret <;> simpa [stepLegal, ha] using hlegal
    · rw [he] at hrun
      cases hrun
  · intro seed t h D q hrun
    rw [hpRun] at hrun
    rcases he : run R profile policy seed (.inl base) t with u | e
    · rw [he] at hrun
      cases hrun
    · have ht : T ≤ t := by
        by_contra! hn
        have hcontr := returned_at_le R profile policy seed (.inl base) e hn.le he
        rw [hT] at hcontr
        cases hcontr
      have hout := hgood seed (t-T) e ((htail seed t ht).symm.trans he)
      rw [he] at hrun
      cases hrun
      exact hout
  · filter_upwards [hstop] with seed hx
    obtain ⟨t,⟨h,D,q⟩,he⟩ := hx
    refine ⟨T+t,h,D,q,?_⟩
    rw [hpRun, run_add, hT, he]
    rfl
  · have hb (seed : Seed) (t : ℕ) :
        ((p.run profile policy seed t).queryCount : ℝ≥0∞) ≤ (T : ℝ≥0∞) + extra seed := by
      by_cases ht : T ≤ t
      · rw [hpRun, htail seed t ht]
        exact hCount ▸ hcost seed (t-T)
      · have hle : (p.run profile policy seed t).queryCount ≤ T := by
          have hmono := FairDivision.Cake.Replay.monotone_queryCount_runFrom
            p profile policy seed (.running History.empty QueryHistory.empty 0)
          have hf : (p.run profile policy seed t).queryCount ≤
              (p.run profile policy seed T).queryCount := hmono (not_le.mp ht).le
          rw [hpRun seed T, hT] at hf
          exact hCount ▸ hf
        exact (show ((p.run profile policy seed t).queryCount : ℝ≥0∞) ≤ (T : ℝ≥0∞) by
          exact_mod_cast hle).trans (le_add_of_nonneg_right zero_le)
    have hQ : p.expectedQueries profile policy ≤ (T : ℝ≥0∞) + 9217 := by
      calc
        _ ≤ ∫⁻ seed, (T : ℝ≥0∞) + extra seed ∂seedLaw :=
          lintegral_mono fun seed => iSup_le (hb seed)
        _ = (T : ℝ≥0∞) + ∫⁻ seed, extra seed ∂seedLaw := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ _ := add_le_add_right hextra _
    have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl : 0 ≤ Real.log (1/α) := Real.log_nonneg ((le_div_iff₀ hα.1).2 (by linarith [hα.2]))
    have hm : (j : ℝ) ≤ Real.log (1/α) / Real.log 2 := (le_div_iff₀ hpos).2 hlogs
    have hdiv : 0 ≤ 2 / Real.log 2 := by positivity
    calc
      _ ≤ (T : ℝ≥0∞) + 9217 := hQ
      _ = ENNReal.ofReal ((T+9217 : ℕ) : ℝ) := by
        rw [ENNReal.ofReal_natCast]
        simpa only [Nat.cast_ofNat] using
          (Nat.cast_add (R := ℝ≥0∞) T 9217).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        dsimp [T]
        push_cast
        have he : 2 * (Real.log (1/α) / Real.log 2) =
            (2 / Real.log 2) * Real.log (1/α) := by ring
        have hf := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)
        rw [he] at hf
        nlinarith)

end Controller

def twoWeights (lam : ℝ) (i : Agent 2) : ℝ := if i = 0 then lam else 1-lam

def ShareAllowed (kind : Kind) (actual target : ℝ) : Prop :=
  match kind with
  | .cake => target ≤ actual
  | .burntCake => actual ≤ target

def MeetsOn {n : ℕ} (kind : Kind) (S : Set Point) (weights : Agent n → ℝ)
    (profile : Profile n) (D : Division n) : Prop :=
  ∀ i, ShareAllowed kind ((profile i).measure.real (D.piece i))
    (weights i * (profile i).measure.real S)

def FreshCuts {n : ℕ} (old : Finset Point) (h : History n) (D : Division n) : Prop :=
  ∀ x ∈ endpoints D \ old, h.HasCut x

def DrawGapAt {n : ℕ} (p : Protocol n) (profile : Profile n) (gap : ℕ) : Prop :=
  ∀ policy : CutPolicy n, policy.Legal profile → ∀ seed t h tr d,
    p.run profile policy seed t = .running h tr d →
    ∃ u ≤ gap + 1, tr.1 < (p.run profile policy seed (t + u)).queryCount ∨
      ∃ hf D q, p.run profile policy seed (t + u) = .returned hf D q

def SplitterSpec {n : ℕ} (p : Protocol n) (B : ℝ)
    (ok : Profile n → History n → Division n → Prop) : Prop :=
  ∀ profile policy, policy.Legal profile →
    p.Legal profile policy ∧
    (∀ seed t h D q, p.run profile policy seed t = .returned h D q → ok profile h D) ∧
    (∀ᵐ seed ∂seedLaw, ∃ t h D q, p.run profile policy seed t = .returned h D q) ∧
    p.expectedQueries profile policy ≤ ENNReal.ofReal B ∧ DrawGapAt p profile 4

def MeasurableFamily {X : Type*} [MeasurableSpace X] {n : ℕ} (f : X → Protocol n) : Prop :=
  Measurable (fun z : X × History n => (f z.1).next z.2)

def provisionalWeight (kind : Kind) (lam : ℝ) : ℝ :=
  match kind with
  | .cake => lam
  | .burntCake => 1-lam

def reflects (kind : Kind) : Bool :=
  match kind with
  | .cake => false
  | .burntCake => true

def smallerLabel (r : ℝ) : Agent 2 := if r ≤ 1/2 then 0 else 1
def largerLabel (r : ℝ) : Agent 2 := if r ≤ 1/2 then 1 else 0
def smallWeight (r : ℝ) : ℝ := min r (1-r)

def family (kind : Kind) (z : Interval × ℝ) : Protocol 2 :=
  let r := provisionalWeight kind z.2
  Controller.protocol (reflects kind) z.1 (smallerLabel r) (largerLabel r) (smallWeight r)

private theorem measurable_provisionalWeight (kind : Kind) : Measurable (provisionalWeight kind) := by
  cases kind
  · exact measurable_id
  · exact measurable_const.sub measurable_id

theorem measurable_family (kind : Kind) : MeasurableFamily (family kind) := by
  let X := (Interval × ℝ) × History 2
  let r (z : X) := provisionalWeight kind z.1.2
  have hr : Measurable r := (measurable_provisionalWeight kind).comp measurable_fst.snd
  have hsmall : Measurable (fun z : X => smallerLabel (r z)) :=
    Measurable.ite (measurableSet_le hr measurable_const) measurable_const measurable_const
  have hlarge : Measurable (fun z : X => largerLabel (r z)) :=
    Measurable.ite (measurableSet_le hr measurable_const) measurable_const measurable_const
  have hα : Measurable (fun z : X => smallWeight (r z)) :=
    hr.min (measurable_const.sub hr)
  exact (Controller.measurable_protocol (reflects kind)).comp
    ((measurable_fst.fst.prodMk (hsmall.prodMk (hlarge.prodMk hα))).prodMk measurable_snd)

private theorem labels_distinct (r : ℝ) : smallerLabel r ≠ largerLabel r := by
  by_cases h : r ≤ 1/2
  · rw [smallerLabel, largerLabel, ite_eq_left h, ite_eq_left h]
    decide
  · rw [smallerLabel, largerLabel, ite_eq_right h, ite_eq_right h]
    decide

private theorem smallWeight_range {r : ℝ} (h : 0 < r ∧ r < 1) :
    0 < smallWeight r ∧ smallWeight r ≤ 1/2 := by
  refine ⟨lt_min h.1 (sub_pos.mpr h.2), ?_⟩
  by_cases hsmall : r ≤ 1/2
  · exact (min_le_left _ _).trans hsmall
  · exact (min_le_right _ _).trans (by linarith [lt_of_not_ge hsmall])

private theorem reflection_min (kind : Kind) (lam : ℝ) :
    smallWeight (provisionalWeight kind lam) = min lam (1-lam) := by
  cases kind
  · rfl
  · change min (1-lam) (1-(1-lam)) = _
    rw [show 1-(1-lam)=lam by ring, min_comm]

private theorem fresh_of_recorded {I : Interval} {h : History 2} {D : Division 2}
    (hc : Controller.CutsRecorded I h D) : FreshCuts {I.1,I.2.1} h D := by
  intro x hx
  obtain ⟨hi, ho⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
  rcases hc j x hj with hx | hx | hh
  · exact (ho (by simp [hx])).elim
  · exact (ho (by simp [hx])).elim
  · exact hh

private theorem satisfies_weights (kind : Kind) (I : Interval) (lam : ℝ) (profile : Profile 2)
    (e : Controller.Exit)
    (h : Controller.GoodOutcome (reflects kind) profile I
      (smallerLabel (provisionalWeight kind lam)) (largerLabel (provisionalWeight kind lam))
      (smallWeight (provisionalWeight kind lam)) e) :
    MeetsOn kind I.points (twoWeights lam) profile e.2.1 := by
  intro i
  have he : (profile i).measure.real I.points = (profile i).eval I.1 I.2.1 :=
    measureReal_congr (Controller.interval_ae_closed (profile i) I)
  unfold Controller.GoodOutcome at h
  have hw := h.2.2.2
  rw [he]
  cases kind
  · change _ ∧ _ at hw
    simp only [provisionalWeight] at hw
    by_cases hl : lam ≤ 1/2
    · have hm : lam ≤ 1-lam := by linarith
      have hs : smallerLabel lam = 0 := ite_eq_left hl
      have hb : largerLabel lam = 1 := ite_eq_left hl
      simp only [hs, hb, smallWeight, min_eq_left hm] at hw
      fin_cases i
      · exact hw.1
      · exact hw.2
    · have hm : 1-lam ≤ lam := by linarith [lt_of_not_ge hl]
      have hs : smallerLabel lam = 1 := ite_eq_right hl
      have hb : largerLabel lam = 0 := ite_eq_right hl
      simp only [hs, hb, smallWeight, min_eq_right hm] at hw
      rw [show 1-(1-lam)=lam by ring] at hw
      fin_cases i
      · exact hw.2
      · exact hw.1
  · change _ ∧ _ at hw
    simp only [provisionalWeight] at hw
    by_cases hl : 1-lam ≤ 1/2
    · have hm : 1-lam ≤ 1-(1-lam) := by linarith
      have hs : smallerLabel (1-lam) = 0 := ite_eq_left hl
      have hb : largerLabel (1-lam) = 1 := ite_eq_left hl
      simp only [hs, hb, smallWeight, min_eq_left hm] at hw
      rw [show 1-(1-lam)=lam by ring] at hw
      fin_cases i
      · exact hw.1
      · exact hw.2
    · have hm : 1-(1-lam) ≤ 1-lam := by linarith [lt_of_not_ge hl]
      have hs : smallerLabel (1-lam) = 1 := ite_eq_right hl
      have hb : largerLabel (1-lam) = 0 := ite_eq_right hl
      simp only [hs, hb, smallWeight, min_eq_right hm] at hw
      rw [show 1-(1-lam)=lam by ring] at hw
      fin_cases i
      · exact hw.2
      · exact hw.1

/-- The real-weight local splitter, with unrestricted legal plateau replies. -/
theorem weightedTwo :
    ∃ C : ℝ, 0 < C ∧ ∀ kind : Kind, ∃ f : Interval × ℝ → Protocol 2,
      MeasurableFamily f ∧ ∀ (I : Interval) (lam : ℝ),
        I.1 < I.2.1 → 0 < lam → lam < 1 →
        SplitterSpec (f (I, lam)) (C * splitFactor lam) fun profile h D =>
          CanonicalCuts.CanonicalOn I D ∧ MeetsOn kind I.points (twoWeights lam) profile D ∧
          D.1 ≤ 7 ∧ FreshCuts {I.1,I.2.1} h D := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨9219 + 2 / Real.log 2, by positivity, fun kind =>
    ⟨family kind, measurable_family kind, ?_⟩⟩
  intro I lam hI hlo hhi profile policy hlegal
  let r := provisionalWeight kind lam
  have hr : 0 < r ∧ r < 1 := by
    cases kind
    · exact ⟨hlo,hhi⟩
    · exact ⟨sub_pos.mpr hhi, sub_lt_self _ hlo⟩
  obtain ⟨hA,hB,hC,hD⟩ := Controller.protocol_spec (reflects kind) I hI
    (smallerLabel r) (largerLabel r) (labels_distinct r) (smallWeight r) (smallWeight_range hr)
    profile policy hlegal
  refine ⟨hA, ?_, hC, ?_, Controller.protocol_progress _ _ _ _ _ _⟩
  · intro seed t h D q hout
    have h := hB seed t h D q hout
    exact ⟨h.1, satisfies_weights kind I lam profile _ h, h.2.1, fresh_of_recorded h.2.2.1⟩
  · change _ ≤ ENNReal.ofReal ((9219 + 2 / Real.log 2) * (1 + Real.log (1/min lam (1-lam))))
    rw [← reflection_min kind]
    exact hD

end FairDivision.Cake.WeightedTwo
