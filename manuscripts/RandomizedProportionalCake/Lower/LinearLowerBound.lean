import FairDivision.Cake.Geometry.DivisionGeometry
import FairDivision.Cake.Protocol.LegalCutPolicy
import FairDivision.Cake.Protocol.Replay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Linear lower bound on the length profile

Use a countable family of rational open intervals to fix the replacement
profile before measuring the failing event. The stronger every-tape
correctness assumption also gives a pointwise form of the lower bound.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.LinearLowerBound

open FairDivision.Cake

open MeasureTheory Set FairDivision.Cake.DivisionGeometry
open scoped ENNReal BigOperators

def UniformLength {n : ℕ} (profile : Profile n) : Prop :=
  ∀ i, (profile i).measure = (volume : Measure Point)

def Successful {n : ℕ} (kind : Kind) (profile : Profile n) (D : Division n) : Prop :=
  D.Proportional kind profile ∧
  match kind with
  | .cake => ∀ ⦃i j⦄, i ≠ j → Disjoint (D.piece i) (D.piece j)
  | .burntCake => D.Complete

/-- For cake the proposition only needs pairwise disjoint pieces. Burnt cake
requires a complete division. Correctness may be almost sure for each fixed
profile and legal cut policy. -/
def SolvesAE {n : ℕ} (p : Protocol n) (kind : Kind) : Prop :=
  ∀ profile policy, policy.Legal profile → p.Legal profile policy ∧
    ∀ᵐ seed ∂seedLaw, ∃ t h D q, p.run profile policy seed t = .returned h D q ∧
      Successful kind profile D

def eventAgent {n : ℕ} : Event n → Option (Agent n)
  | .inl (q, _) => some q.1
  | .inr (.inl (q, _)) => some q.1
  | .inr (.inr _) => none

def Queried {n : ℕ} (h : History n) (i : Agent n) : Prop :=
  ∃ j : Fin h.1, eventAgent (h.2 j) = some i

def ViolatingWindow {n : ℕ} (kind : Kind) (D : Division n) (i : Agent n) (a b : ℚ) : Prop :=
  match kind with
  | .cake => Disjoint (D.piece i) (Window a b)
  | .burntCake => Window a b ⊆ D.piece i

theorem exists_uniform_length (n : ℕ) : ∃ profile : Profile n, UniformLength profile := by
  exact ⟨fun _ => ⟨volume, inferInstance, inferInstance⟩, fun _ => rfl⟩

private theorem length_univ : (volume : Measure Point).real univ = 1 := by
  simp [measureReal_def]

private theorem piece_length_eq {n : ℕ} (hn : 2 ≤ n) (kind : Kind) (profile : Profile n)
    (hμ : UniformLength profile) (D : Division n) (hD : Successful kind profile D)
    (i : Agent n) : (volume : Measure Point).real (D.piece i) = 1 / (n : ℝ) := by
  have hprop := fun j => hD.1 j
  have hp (j : Agent n) : (profile j).total = 1 := by
    simpa only [CakeMeasure.total, hμ j] using length_univ
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hconstant : ∑ _j : Agent n, (1 / (n : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  let unionMass := (volume : Measure Point).real (⋃ j, D.piece j)
  have hsum (hd : Pairwise (Function.onFun Disjoint D.piece)) :
      unionMass = ∑ j, (volume : Measure Point).real (D.piece j) :=
    measureReal_iUnion_fintype hd (measurableSet_piece D) (fun j => measure_ne_top _ _)
  cases kind with
  | cake =>
    have hlo (j : Agent n) : 1 / (n : ℝ) ≤ (volume : Measure Point).real (D.piece j) := by
      simpa only [hp j, hμ j] using hprop j
    refine (hlo i).antisymm' (le_of_not_gt fun hlt => ?_)
    have hsumlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hlo j)
      ⟨i, Finset.mem_univ _, hlt⟩
    have hbound : unionMass ≤ 1 := by
      rw [← length_univ]
      exact measureReal_mono (subset_univ _)
    rw [hconstant, ← hsum (fun _ _ hjk => hD.2 hjk)] at hsumlt
    exact (not_lt_of_ge hbound) hsumlt
  | burntCake =>
    have hhi (j : Agent n) : (volume : Measure Point).real (D.piece j) ≤ 1 / (n : ℝ) := by
      simpa only [hp j, hμ j] using hprop j
    refine (hhi i).antisymm (le_of_not_gt fun hlt => ?_)
    have hsumlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hhi j)
      ⟨i, Finset.mem_univ _, hlt⟩
    have hbound : unionMass = 1 := by
      dsimp [unionMass]
      rw [complete_cover D hD.2, length_univ]
    rw [hconstant, ← hsum (complete_pairwise D hD.2), hbound] at hsumlt
    exact (lt_irrefl _) hsumlt

/-- Proportionality fixes every piece’s length when all measures are length. -/
theorem length_division_window {n : ℕ} (hn : 2 ≤ n) (kind : Kind) (profile : Profile n)
    (hμ : UniformLength profile) (D : Division n) (hD : Successful kind profile D)
    (i : Agent n) :
    (volume : Measure Point).real (D.piece i) = 1 / (n : ℝ) ∧
    ∃ a b : ℚ, 0 < a ∧ a < b ∧ b < 1 ∧ ViolatingWindow kind D i a b := by
  have heq := piece_length_eq hn kind profile hμ D hD i
  have hnR : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hpos : 0 < 1 / (n : ℝ) := one_div_pos.2 (zero_lt_one.trans hnR)
  have hlt : 1 / (n : ℝ) < 1 := (div_lt_one (zero_lt_one.trans hnR)).2 hnR
  refine ⟨heq, ?_⟩
  cases kind with
  | cake =>
    have hcompl : 0 < (volume : Measure Point).real (D.piece i)ᶜ := by
      rw [measureReal_compl (measurableSet_piece D i), length_univ, heq]
      linarith
    obtain ⟨x, hx, a, b, ha, hab, hb, _, hwin⟩ :=
      exists_window_off_endpoints D (D.piece i)ᶜ hcompl
    exact ⟨a, b, ha, hab, hb, Set.disjoint_left.2 fun y hy hwindow => hx ((hwin y hwindow i).1 hy)⟩
  | burntCake =>
    rw [← heq] at hpos
    obtain ⟨_, hx, a, b, ha, hab, hb, _, hwin⟩ := exists_window_off_endpoints D (D.piece i) hpos
    exact ⟨a, b, ha, hab, hb, fun y hy => (hwin y hy i).2 hx⟩

private theorem measurableSet_window (a b : ℚ) : MeasurableSet (Window a b) :=
  (measurableSet_lt measurable_const continuous_subtype_val.measurable).inter
    (measurableSet_lt continuous_subtype_val.measurable measurable_const)

theorem window_measure {a b : ℚ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ μ : CakeMeasure, μ.total = 1 ∧ μ.measure (Window a b) = 1 := by
  let l : Point := ⟨a, by
    constructor
    · exact_mod_cast ha.le
    · exact_mod_cast (hab.trans hb).le⟩
  let r : Point := ⟨b, by
    constructor
    · exact_mod_cast (ha.trans hab).le
    · exact_mod_cast hb.le⟩
  let mass := (volume : Measure Point) (Window a b)
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hm : mass ≠ 0 := by
    change (volume : Measure Point) (Ioo l r) ≠ 0
    rw [unitInterval.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (sub_pos.mpr habR)
  have hm' : mass ≠ ⊤ := measure_ne_top _ _
  let m : Measure Point := mass⁻¹ • volume.restrict (Window a b)
  let μ : CakeMeasure := ⟨m, (volume.restrict (Window a b)).smul_finite
    (by simpa using hm), by
      constructor
      intro x
      simp [m, Measure.smul_apply, smul_eq_mul]⟩
  have hwindow : m (Window a b) = 1 := by
    rw [show m (Window a b) = mass⁻¹ * (volume : Measure Point)
        (Window a b ∩ Window a b) by
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_window ..)]]
    rw [inter_self]
    exact ENNReal.inv_mul_cancel hm hm'
  have htotal : m univ = 1 := by
    rw [show m univ = mass⁻¹ * (volume : Measure Point)
        (univ ∩ Window a b) by rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
          univ_inter]]
    rw [univ_inter]
    exact ENNReal.inv_mul_cancel hm hm'
  exact ⟨μ, by simp [CakeMeasure.total, μ, measureReal_def, htotal], hwindow⟩


private def stateHistory {n : ℕ} : RunState n → History n
  | .running h _ _ => h
  | .returned h _ _ => h

private theorem queried_push_iff {n : ℕ} (h : History n) (e : Event n) (i : Agent n) :
    Queried (h.push e) i ↔ eventAgent e = some i ∨ Queried h i := by
  constructor
  · rintro ⟨j, hj⟩
    refine Fin.cases ?_ (fun k => ?_) j hj
    · exact fun he => Or.inl (by simpa [History.push] using he)
    · intro hk
      exact Or.inr ⟨k, by simpa [History.push] using hk⟩
  · rintro (he | ⟨j, hj⟩)
    · exact ⟨(0 : Fin (h.1 + 1)), by simpa [History.push] using he⟩
    · exact ⟨j.succ, by simpa [History.push] using hj⟩

/-- A replacement policy uses the new agent's legal rule only for her own requests. -/
theorem replay_of_unqueried_replacement {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (hpol : policy.Legal profile) (i : Agent n) (μ : CakeMeasure) :
    ∃ otherPolicy : CutPolicy n, otherPolicy.Legal (Function.update profile i μ) ∧
      ∀ seed t h D q, p.run profile policy seed t = .returned h D q → ¬ Queried h i →
        p.run (Function.update profile i μ) otherPolicy seed t = .returned h D q := by
  let changed := Function.update profile i μ
  obtain ⟨new, hnew⟩ := Replay.exists_legal_cutPolicy changed
  let reply (key : QueryHistory n × CutQuery n) :=
    if key.2.1 = i then new.reply key else policy.reply key
  have heq : MeasurableSet {key : QueryHistory n × CutQuery n | key.2.1 = i} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
  let mixed : CutPolicy n := ⟨reply, Measurable.ite heq new.measurable_reply policy.measurable_reply⟩
  have hlegal : mixed.Legal changed := by
    intro h q hq
    by_cases hi : q.1 = i
    · simpa [mixed, reply, hi] using hnew h q hq
    · have hprofile : changed q.1 = profile q.1 := Function.update_of_ne hi _ _
      have hfeas : q.Feasible profile := by
        simpa only [CutQuery.Feasible, hprofile] using hq
      simpa [CutQuery.Answers, hprofile, mixed, reply, hi] using hpol h q hfeas
  have hstep (seed : Seed) (s : RunState n)
      (hm : ¬ Queried (stateHistory (p.advance profile policy seed s)) i) :
      ¬ Queried (stateHistory s) i ∧
        p.advance changed mixed seed s = p.advance profile policy seed s := by
    cases s with
    | returned h D q => exact ⟨hm, rfl⟩
    | running h tr d =>
      cases hn : p.next h with
      | inl req =>
        cases req with
        | inl q =>
          have hmiss : q.1 ≠ i ∧ ¬ Queried h i := by
            simpa [Protocol.advance, hn, stateHistory, queried_push_iff, eventAgent] using hm
          exact ⟨hmiss.2, by simp [Protocol.advance, hn, changed, Function.update_of_ne hmiss.1]⟩
        | inr q =>
          have hmiss : q.1 ≠ i ∧ ¬ Queried h i := by
            simpa [Protocol.advance, hn, stateHistory, queried_push_iff, eventAgent] using hm
          exact ⟨hmiss.2, by simp [Protocol.advance, hn, mixed, reply, hmiss.1]⟩
      | inr action =>
        cases action with
        | inl draw =>
          have hmiss : ¬ Queried h i := by
            simpa [Protocol.advance, hn, stateHistory, queried_push_iff, eventAgent] using hm
          exact ⟨hmiss, by simp [Protocol.advance, hn]⟩
        | inr D =>
          exact ⟨by simpa [Protocol.advance, hn, stateHistory] using hm,
            by simp [Protocol.advance, hn]⟩
  refine ⟨mixed, hlegal, ?_⟩
  intro seed
  have same (t : ℕ) (hm : ¬ Queried (stateHistory (p.run profile policy seed t)) i) :
      p.run changed mixed seed t = p.run profile policy seed t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hs := hstep seed (p.run profile policy seed t) hm
      change p.advance changed mixed seed (p.run changed mixed seed t) = _
      rw [ih hs.1]
      exact hs.2
  intro t h D q ht hi
  rw [same t (by rwa [ht]), ht]

private def queryEventAgent {n : ℕ} : QueryEvent n → Agent n
  | .inl (q, _) => q.1
  | .inr (q, _) => q.1

private def Covers {n q : ℕ} (h : History n) (record : Fin q → Agent n) : Prop :=
  ∀ i, Queried h i → ∃ j, record j = i

private theorem covers_after_query {n : ℕ} (h : History n) (tr : QueryHistory n)
    (e : Event n) (a : QueryEvent n) (he : eventAgent e = some (queryEventAgent a))
    (hc : Covers h (queryEventAgent ∘ tr.2)) :
    Covers (h.push e) (queryEventAgent ∘ (tr.push a).2) := by
  intro i hi
  rcases (queried_push_iff h e i).1 hi with hin | hprev
  · exact ⟨(0 : Fin (tr.1 + 1)), by simpa [QueryHistory.push, he] using hin⟩
  · obtain ⟨j, hj⟩ := hc i hprev
    exact ⟨j.succ, by simpa [QueryHistory.push, Function.comp_apply] using hj⟩

private def StateCovers {n : ℕ} : RunState n → Prop
  | .running h tr _ => Covers h (queryEventAgent ∘ tr.2)
  | .returned h _ q => ∃ records : Fin q → Agent n, Covers h records

private theorem run_stateCovers {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (t : ℕ) :
    StateCovers (p.run profile policy seed t) := by
  induction t with
  | zero =>
    intro i hi
    obtain ⟨j, _⟩ := hi
    exact j.elim0
  | succ t ih =>
    change StateCovers (p.advance profile policy seed (p.run profile policy seed t))
    cases hs : p.run profile policy seed t with
    | returned => rwa [hs] at ih
    | running h tr d =>
      simp only [hs, StateCovers] at ih
      cases hn : p.next h with
      | inl q =>
        cases q with
        | inl req =>
          let answer := (profile req.1).eval req.2.1 req.2.2
          simpa only [Protocol.advance, hn, StateCovers] using
            covers_after_query h tr (.inl (req, answer)) (.inl (req, answer)) rfl ih
        | inr req =>
          let answer := policy.reply (tr, req)
          simpa only [Protocol.advance, hn, StateCovers] using
            covers_after_query h tr (.inr (.inl (req, answer))) (.inr (req, answer)) rfl ih
      | inr action =>
        cases action with
        | inl draw =>
          simp only [Protocol.advance, hn, StateCovers]
          intro i hi
          exact ih i (by simpa [queried_push_iff, eventAgent] using hi)
        | inr D =>
          simpa only [Protocol.advance, hn, StateCovers] using
            Exists.intro (queryEventAgent ∘ tr.2) ih

private theorem queryCount_ge_of_all_queried {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) {t : ℕ} {h : History n} {D : Division n} {q : ℕ}
    (ht : p.run profile policy seed t = .returned h D q) (hQ : ∀ i, Queried h i) : n ≤ q := by
  have hc := run_stateCovers p profile policy seed t
  rw [ht] at hc
  obtain ⟨r, hr⟩ : ∃ r : Fin q → Agent n, Covers h r := hc
  have hi : ∀ i, ∃ j, r j = i := fun i => hr i (hQ i)
  choose f hf using hi
  have hinj : Function.Injective f := fun i k h =>
    (hf i).symm.trans ((congrArg r h).trans (hf k))
  simpa using Fintype.card_le_of_injective f hinj

private theorem successful_of_return {n : ℕ} (p : Protocol n) (kind : Kind)
    {profile : Profile n} {policy : CutPolicy n} {seed : Seed}
    {t : ℕ} {h : History n} {D : Division n} {q : ℕ}
    (ht : p.run profile policy seed t = .returned h D q)
    (hs : ∃ u h' D' q', p.run profile policy seed u = .returned h' D' q' ∧
      Successful kind profile D') : Successful kind profile D := by
  obtain ⟨u, h', D', q', hu, hD'⟩ := hs
  rcases le_total t u with htu | hut
  · have he := Replay.runFrom_return_absorbing p profile policy seed _ ht htu
    rw [← Protocol.run, hu] at he
    cases he
    exact hD'
  · have he := Replay.runFrom_return_absorbing p profile policy seed _ hu hut
    rw [← Protocol.run, ht] at he
    cases he
    exact hD'

private theorem not_proportional_replacement {n : ℕ} (hn : 2 ≤ n) (kind : Kind)
    (profile : Profile n) (D : Division n) (i : Agent n) (a b : ℚ) (μ : CakeMeasure)
    (htotal : μ.total = 1) (hwindow : μ.measure (Window a b) = 1)
    (hw : ViolatingWindow kind D i a b) :
    ¬ D.Proportional kind (Function.update profile i μ) := by
  intro h
  have hi := h i
  simp only [Function.update_self, htotal] at hi
  have hmw : μ.measure.real (Window a b) = 1 := by simp [measureReal_def, hwindow]
  have hnR : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  cases kind with
  | cake =>
    have hc : μ.measure.real (Window a b)ᶜ = 0 := by
      rw [measureReal_compl (measurableSet_window a b), hmw]
      change μ.total - 1 = 0
      simp [htotal]
    have hle : μ.measure.real (D.piece i) ≤ 0 := by
      rw [← hc]
      exact measureReal_mono (fun _ hx => Set.disjoint_left.mp hw hx)
    exact (not_le_of_gt (one_div_pos.2 (zero_lt_one.trans hnR))) (hi.trans hle)
  | burntCake =>
    have hle : 1 ≤ μ.measure.real (D.piece i) := by
      rw [← hmw]
      exact measureReal_mono hw
    exact (not_le_of_gt ((div_lt_one (zero_lt_one.trans hnR)).2 hnR)) (hle.trans hi)

private abbrev RationalWindow :=
  {w : ℚ × ℚ // 0 < w.1 ∧ w.1 < w.2 ∧ w.2 < 1}

private def windowValuation (w : RationalWindow) : CakeMeasure :=
  (window_measure w.property.1 w.property.2.1 w.property.2.2).choose

private theorem windowValuation_spec (w : RationalWindow) :
    (windowValuation w).total = 1 ∧ (windowValuation w).measure (Window w.val.1 w.val.2) = 1 :=
  (window_measure w.property.1 w.property.2.1 w.property.2.2).choose_spec

private def replacementPolicy {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (hpol : policy.Legal profile) (i : Agent n)
    (w : RationalWindow) : CutPolicy n :=
  (replay_of_unqueried_replacement p profile policy hpol i (windowValuation w)).choose

private theorem replacementPolicy_legal {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (hpol : policy.Legal profile) (i : Agent n) (w : RationalWindow) :
    (replacementPolicy p profile policy hpol i w).Legal
      (Function.update profile i (windowValuation w)) :=
  (replay_of_unqueried_replacement p profile policy hpol i (windowValuation w)).choose_spec.1

private def SuccessfulReturn {n : ℕ} (p : Protocol n) (kind : Kind) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) : Prop :=
  ∃ t h D q, p.run profile policy seed t = .returned h D q ∧ Successful kind profile D

private theorem lower_bound_on_common_success {n : ℕ} (hn : 2 ≤ n) (p : Protocol n)
    (kind : Kind) (profile : Profile n) (hμ : UniformLength profile) (policy : CutPolicy n)
    (hpol : policy.Legal profile) (seed : Seed) (hs : SuccessfulReturn p kind profile policy seed)
    (hw : ∀ i w, SuccessfulReturn p kind (Function.update profile i (windowValuation w))
      (replacementPolicy p profile policy hpol i w) seed) :
    ∃ t h D q, p.run profile policy seed t = .returned h D q ∧
      (∀ i, Queried h i) ∧ n ≤ q ∧ (n : ℝ≥0∞) ≤ p.queryCost profile policy seed := by
  obtain ⟨t, h, D, q, ht, hD⟩ := hs
  have hQ (i : Agent n) : Queried h i := by
    by_contra hmiss
    obtain ⟨a, b, ha, hab, hb, hwin⟩ := (length_division_window hn kind profile hμ D hD i).2
    let w : RationalWindow := ⟨(a, b), ha, hab, hb⟩
    have hreplay := (replay_of_unqueried_replacement p profile policy hpol i
      (windowValuation w)).choose_spec.2 seed t h D q ht hmiss
    have hbad := successful_of_return p kind hreplay (hw i w)
    exact not_proportional_replacement hn kind profile D i a b (windowValuation w)
      (windowValuation_spec w).1 (windowValuation_spec w).2 hwin hbad.1
  have hcount := queryCount_ge_of_all_queried p profile policy seed ht hQ
  refine ⟨t, h, D, q, ht, hQ, hcount, ?_⟩
  rw [Replay.queryCost_of_return p profile policy seed ht]
  exact_mod_cast hcount

/-- Proposition `prop:lower` on the length profile for every legal tie policy.
Intersect the correctness events for all rational windows before fixing the tape. -/
theorem linear_query_lower_bound {n : ℕ} (hn : 2 ≤ n) (p : Protocol n) (kind : Kind)
    (correct : SolvesAE p kind) (profile : Profile n) (hμ : UniformLength profile)
    (policy : CutPolicy n) (hpol : policy.Legal profile) :
    ∀ᵐ seed ∂seedLaw, ∃ t h D q,
      p.run profile policy seed t = .returned h D q ∧
      (∀ i, Queried h i) ∧ n ≤ q ∧ (n : ℝ≥0∞) ≤ p.queryCost profile policy seed := by
  have hall : ∀ᵐ seed ∂seedLaw, ∀ i w, SuccessfulReturn p kind
      (Function.update profile i (windowValuation w)) (replacementPolicy p profile policy hpol i w)
      seed := ae_all_iff.2 fun i => ae_all_iff.2 fun w =>
    (correct _ _ (replacementPolicy_legal p profile policy hpol i w)).2
  filter_upwards [(correct profile policy hpol).2, hall] with seed hs hw
  exact lower_bound_on_common_success hn p kind profile hμ policy hpol seed hs hw

/-- Every-tape correctness gives the same lower bound on each individual tape. -/
theorem linear_query_lower_bound_every_tape {n : ℕ} (hn : 2 ≤ n) (p : Protocol n) (kind : Kind)
    (correct : p.Solves kind (fun _ _ => True)) (profile : Profile n) (hμ : UniformLength profile)
    (policy : CutPolicy n) (hpol : policy.Legal profile) (seed : Seed) :
    ∃ t h D q, p.run profile policy seed t = .returned h D q ∧
      (∀ i, Queried h i) ∧ n ≤ q ∧ (n : ℝ≥0∞) ≤ p.queryCost profile policy seed := by
  have successful (profile : Profile n) (policy : CutPolicy n) (hpol : policy.Legal profile) :
      SuccessfulReturn p kind profile policy seed := by
    obtain ⟨t, h, D, q, ht, hc, hp, _⟩ := (correct profile policy hpol).2 seed
    refine ⟨t, h, D, q, ht, hp, ?_⟩
    cases kind
    · exact fun _ _ hij => complete_pairwise D hc hij
    · exact hc
  exact lower_bound_on_common_success hn p kind profile hμ policy hpol seed
    (successful profile policy hpol) (fun i w =>
      successful _ _ (replacementPolicy_legal p profile policy hpol i w))

end RandomizedProportionalCake.LinearLowerBound
