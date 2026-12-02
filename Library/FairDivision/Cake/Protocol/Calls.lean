import FairDivision.Cake.Protocol.PhaseCost

/-! # Compiling observed transitions into a history-only protocol -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024

noncomputable section

namespace FairDivision.Cake.Calls

open MeasureTheory Set

variable {S : Type*} {n : ℕ}

private def scanAt (step : S × Event n → S) (base : ℕ) (start : S) :
    (m : ℕ) → (Fin m → Event n) → S
  | 0, _ => start
  | m + 1, events => if m < base then start else
      step (scanAt step base start m (Fin.tail events), events 0)

/-- Recover the observed state using only events added after the frozen start.
The protocol and its cut policy can still read the full physical history. -/
def scan (step : S × Event n → S) (base : ℕ) (start : S) (h : History n) : S :=
  scanAt step base start h.1 h.2

theorem scan_of_le (step : S × Event n → S) (base : ℕ) (start : S)
    (h : History n) (hle : h.1 ≤ base) : scan step base start h = start := by
  rcases h with ⟨_ | m, events⟩
  · rfl
  · have hm : m < base := by exact hle
    simp [scan, scanAt, hm]

theorem scan_push (step : S × Event n → S) (base : ℕ) (start : S)
    (h : History n) (e : Event n) (hle : base ≤ h.1) :
    scan step base start (h.push e) = step (scan step base start h, e) := by
  rcases h with ⟨m, events⟩
  have hm : ¬m < base := not_lt_of_ge hle
  simp [scan, History.push, scanAt, hm]

private theorem measurable_scanAt [MeasurableSpace S] (step : S × Event n → S)
    (hstep : Measurable step) (m : ℕ) :
    Measurable (fun z : (ℕ × S) × (Fin m → Event n) => scanAt step z.1.1 z.1.2 m z.2) := by
  induction m with
  | zero => exact measurable_fst.snd
  | succ m ih =>
    have htail : Measurable (Fin.tail : (Fin (m + 1) → Event n) → Fin m → Event n) :=
      Measurable.of_eval fun j => measurable_pi_apply j.succ
    have hprev := ih.comp (measurable_fst.prodMk (htail.comp measurable_snd))
    have hlast := (measurable_pi_apply (X := fun _ : Fin (m + 1) => Event n) 0).comp
      (measurable_snd : Measurable (Prod.snd : (ℕ × S) × (Fin (m + 1) → Event n) → _))
    simp only [scanAt]
    exact Measurable.ite
      (measurableSet_lt measurable_const measurable_fst.fst) measurable_fst.snd
      (hstep.comp (hprev.prodMk hlast))

theorem measurable_scan [MeasurableSpace S] (step : S × Event n → S) (hstep : Measurable step) :
    Measurable (fun z : (ℕ × S) × History n => scan step z.1.1 z.1.2 z.2) :=
  Replay.measurable_prod_sigma (measurable_scanAt step hstep)

theorem historyFold [MeasurableSpace S] (step : S × Event n → S) (hstep : Measurable step) :
    ∃ fold : (ℕ × S) × History n → S, Measurable fold ∧
      (∀ base s h, h.1 ≤ base → fold ((base, s), h) = s) ∧
      ∀ base s h e, base ≤ h.1 →
        fold ((base, s), h.push e) = step (fold ((base, s), h), e) :=
  ⟨_, measurable_scan step hstep, scan_of_le step, scan_push step⟩

def compile [MeasurableSpace S] (step : S × Event n → S) (emit : S → Step n)
    (hstep : Measurable step) (hemit : Measurable emit) (base : ℕ) (start : S) : Protocol n where
  next h := emit (scan step base start h)
  measurable_next := by
    have h : Measurable (fun events : History n => ((base, start), events)) :=
      measurable_const.prodMk measurable_id
    exact hemit.comp ((measurable_scan step hstep).comp h)

/-- The family is jointly measurable in the start state, frozen length, and live history. -/
theorem measurable_compile [MeasurableSpace S] (step : S × Event n → S) (emit : S → Step n)
    (hstep : Measurable step) (hemit : Measurable emit) :
    Measurable (fun z : (ℕ × S) × History n => (compile step emit hstep hemit z.1.1 z.1.2).next
      z.2) :=
  hemit.comp (measurable_scan step hstep)

open scoped ENNReal


def MeasurableFamily {X : Type*} [MeasurableSpace X] {n : ℕ}
    (family : X → Protocol n) : Prop :=
  Measurable (fun z : X × History n => (family z.1).next z.2)

/-- Charge only newly paid queries after the arbitrary supplied entry state. -/
def PrefixCharge {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (seed : Seed) (initial : RunState n) (t : ℕ) : ℝ≥0∞ :=
  (((p.runFrom profile policy seed initial t).queryCount - initial.queryCount : ℕ) : ℝ≥0∞)

/-- A deterministic bound on consecutive draws after the supplied entry. -/
def StartProgress {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (h : History n) (qh : QueryHistory n) (gap : ℕ) : Prop :=
  ∀ seed t h' tr d, p.runFrom profile policy seed (.running h qh 0) t = .running h' tr d →
    ∃ u ≤ gap + 1,
      tr.1 < (p.runFrom profile policy seed (.running h qh 0) (t + u)).queryCount ∨
      ∃ hf D q, p.runFrom profile policy seed (.running h qh 0) (t + u) = .returned hf D q

theorem measurable_family_runFrom {X : Type*} [MeasurableSpace X] {n : ℕ}
    (family : X → Protocol n) (hf : MeasurableFamily family)
    (profile : Profile n) (policy : CutPolicy n) (t : ℕ) :
    Measurable (fun z : (X × RunState n) × Seed =>
      (family z.1.1).runFrom profile policy z.2 z.1.2 t) := by
  induction t with
  | zero => exact measurable_fst.snd
  | succ t ih =>
    exact (Replay.measurable_family_advance family hf profile policy).comp
      ((measurable_fst.fst.prodMk measurable_snd).prodMk ih)

theorem measurable_prefixCharge {X : Type*} [MeasurableSpace X] {n : ℕ}
    (family : X → Protocol n) (hf : MeasurableFamily family)
    (profile : Profile n) (policy : CutPolicy n) (t : ℕ) :
    Measurable (fun z : (X × RunState n) × Seed =>
      PrefixCharge (family z.1.1) profile policy z.2 z.1.2 t) := by
  have hfinal := Replay.measurable_queryCount.comp
    (measurable_family_runFrom family hf profile policy t)
  have hstart := Replay.measurable_queryCount.comp
    (measurable_fst.snd : Measurable (fun z : (X × RunState n) × Seed => z.1.2))
  exact (measurable_of_countable (fun v : ℕ × ℕ => ((v.1 - v.2 : ℕ) : ℝ≥0∞))).comp
    (hfinal.prodMk hstart)

/-- A timed-out or inactive phase pays no child charge, at every finite horizon. -/
theorem bounded_handoff_cost {X : Type*} [MeasurableSpace X] {n : ℕ}
    (phase : Replay.PhaseCursor n) (hHit : MeasurableSet phase.hit) (hKeep : phase.KeepsCursor)
    (input : ℕ × RunState n → X × RunState n) (hInput : Measurable input)
    (active : Set (X × RunState n)) (hActive : MeasurableSet active)
    (family : X → Protocol n) (hf : MeasurableFamily family)
    (profile : Profile n) (policy : CutPolicy n) (bound : X × RunState n → ℝ≥0∞)
    (hBound : ∀ x ∈ active, ∀ t,
      (∫⁻ tail, PrefixCharge (family x.1) profile policy tail x.2 t ∂seedLaw) ≤ bound x) :
    ∀ t, (∫⁻ seed, phase.postCost input
      (Replay.PhaseCursor.gateCost active fun z : (X × RunState n) × Seed =>
        PrefixCharge (family z.1.1) profile policy z.2 z.1.2 t) seed ∂seedLaw) ≤
      ∫⁻ seed, active.indicator bound (input (phase.checkpoint seed)) ∂seedLaw := by
  intro t
  exact phase.expected_activeCost_le_weighted hHit hKeep hInput
    (measurable_prefixCharge family hf profile policy t) hActive bound
    (fun seed h => hBound (input (phase.checkpoint seed)) h t)



/-- Keep each interval and its endpoint flags while changing its label. -/
def relabel {m n : ℕ} (owner : Agent m → Agent n) (D : Division m) : Division n :=
  ⟨D.1, fun j => (owner (D.2 j).1, (D.2 j).2)⟩

def scaleCut {m n : ℕ} (scale : Agent n → ℝ) (owner : Agent m → Agent n)
    (q : CutQuery m) : CutQuery n := (owner q.1, q.2.1, scale (owner q.1) * q.2.2)

def mapEval {m n : ℕ} (owner : Agent m → Agent n) (q : EvalQuery m) : EvalQuery n :=
  (owner q.1, q.2.1, q.2.2)

def liftReply {m n : ℕ} (scale : Agent n → ℝ) (owner : Agent m → Agent n) :
    QueryEvent m → QueryEvent n
  | .inl (q, v) => .inl (mapEval owner q, scale (owner q.1) * v)
  | .inr (q, x) => .inr (scaleCut scale owner q, x)

private abbrev Log (E : Type*) := Σ l : ℕ, Fin l → E

private def prependMapped {A B : Type*} (map : A → B) (entry : Log B) (suffix : Log A) :
    Log B :=
  ⟨suffix.1 + entry.1, Fin.append (map ∘ suffix.2) entry.2⟩

/-- Preserve the chronological entry prefix of the newest-first transcript. -/
def prependLifted {m n : ℕ} (scale : Agent n → ℝ) (owner : Agent m → Agent n)
    (entry : QueryHistory n) (suffix : QueryHistory m) : QueryHistory n :=
  prependMapped (liftReply scale owner) entry suffix

def liftEvent {m n : ℕ} (scale : Agent n → ℝ) (owner : Agent m → Agent n) :
    Event m → Event n
  | .inl (q, v) => .inl (mapEval owner q, scale (owner q.1) * v)
  | .inr (.inl (q, x)) => .inr (.inl (scaleCut scale owner q, x))
  | .inr (.inr x) => .inr (.inr x)

def liftHistory {m n : ℕ} (scale : Agent n → ℝ) (owner : Agent m → Agent n)
    (entry : History n) (suffix : History m) : History n :=
  prependMapped (liftEvent scale owner) entry suffix

def liftState {m n : ℕ} (scale : Agent n → ℝ) (owner : Agent m → Agent n)
    (entry : History n) (entryQueries : QueryHistory n) : RunState m → RunState n
  | .running h tr d =>
      .running (liftHistory scale owner entry h) (prependLifted scale owner entryQueries tr) d
  | .returned h D q => .returned (liftHistory scale owner entry h) (relabel owner D)
      (entryQueries.1 + q)

def ScaledPullback {m n : ℕ} (profile : Profile n) (localProfile : Profile m)
    (owner : Agent m → Agent n) (scale : Agent n → ℝ) : Prop :=
  ∀ i, 0 < scale (owner i) ∧ ∀ S : Set Point,
    (localProfile i).measure.real S = (profile (owner i)).measure.real S / scale (owner i)

abbrev RouteInput (X : Type*) (m n : ℕ) :=
  X × ((Agent m → Agent n) × ((Agent n → ℝ) × History n))

private theorem heq_comp_finCast {E : Type*} {k l : ℕ} (h : k = l) (es : Fin l → E) :
    HEq (es ∘ Fin.cast h) es := by
  subst l
  rfl

private theorem prependMapped_empty {A B : Type*} (map : A → B) (entry : Log B) :
    prependMapped map entry ⟨0, Fin.elim0⟩ = entry := by
  rcases entry with ⟨l, es⟩
  apply Sigma.ext (Nat.zero_add l)
  change HEq (Fin.append (map ∘ (Fin.elim0 : Fin 0 → A)) es) es
  rw [Fin.append_left_nil _ _ rfl]
  exact heq_comp_finCast _ _

private theorem prependMapped_push {A B : Type*}
    (map : A → B) (entry : Log B) (suffix : Log A) (e : A) :
    prependMapped map entry ⟨suffix.1 + 1, Fin.cons e suffix.2⟩ =
      ⟨(prependMapped map entry suffix).1 + 1,
         Fin.cons (map e) (prependMapped map entry suffix).2⟩ := by
  rcases entry with ⟨l, es⟩
  rcases suffix with ⟨k, ss⟩
  change (⟨(k + 1) + l, Fin.append (map ∘ Fin.cons e ss) es⟩ : Log B) =
    ⟨(k + l) + 1, Fin.cons (map e) (Fin.append (map ∘ ss) es)⟩
  rw [Fin.comp_cons, Fin.append_cons]
  exact Sigma.ext (Nat.add_right_comm k 1 l)
    (heq_comp_finCast (Nat.add_right_comm k 1 l) (Fin.cons (map e) (Fin.append (map ∘ ss) es)))

private theorem liftHistory_empty {m n : ℕ} (scale : Agent n → ℝ)
    (owner : Agent m → Agent n) (entry : History n) :
    liftHistory scale owner entry History.empty = entry :=
  prependMapped_empty _ _

private theorem prependLifted_empty {m n : ℕ} (scale : Agent n → ℝ)
    (owner : Agent m → Agent n) (entry : QueryHistory n) :
    prependLifted scale owner entry QueryHistory.empty = entry :=
  prependMapped_empty _ _

private theorem liftHistory_push {m n : ℕ} (scale : Agent n → ℝ)
    (owner : Agent m → Agent n) (entry : History n) (h : History m) (e : Event m) :
    liftHistory scale owner entry (h.push e) =
      (liftHistory scale owner entry h).push (liftEvent scale owner e) :=
  prependMapped_push _ _ _ _

private theorem prependLifted_push {m n : ℕ} (scale : Agent n → ℝ)
    (owner : Agent m → Agent n) (entry : QueryHistory n) (h : QueryHistory m)
    (e : QueryEvent m) :
    prependLifted scale owner entry (h.push e) =
      (prependLifted scale owner entry h).push (liftReply scale owner e) :=
  prependMapped_push _ _ _ _

private theorem normalizedEval {m n : ℕ} {profile : Profile n} {localProfile : Profile m}
    {owner : Agent m → Agent n} {scale : Agent n → ℝ}
    (hs : ScaledPullback profile localProfile owner scale) (i : Agent m) (a b : Point) :
    (localProfile i).eval a b = (profile (owner i)).eval a b / scale (owner i) :=
  (hs i).2 (Icc a b)

private theorem physicalEval {m n : ℕ} {profile : Profile n} {localProfile : Profile m}
    {owner : Agent m → Agent n} {scale : Agent n → ℝ}
    (hs : ScaledPullback profile localProfile owner scale) (i : Agent m) (a b : Point) :
    (profile (owner i)).eval a b = scale (owner i) * (localProfile i).eval a b := by
  rw [normalizedEval hs]
  field_simp [(hs i).1.ne']

private theorem feasible_scaleCut {m n : ℕ} {profile : Profile n} {localProfile : Profile m}
    {owner : Agent m → Agent n} {scale : Agent n → ℝ}
    (hs : ScaledPullback profile localProfile owner scale) (q : CutQuery m)
    (hq : q.Feasible localProfile) : (scaleCut scale owner q).Feasible profile := by
  rcases hq with ⟨h₀, h₁⟩
  change 0 ≤ scale (owner q.1) * q.2.2 ∧
    scale (owner q.1) * q.2.2 ≤ (profile (owner q.1)).eval q.2.1 1
  rw [physicalEval hs]
  exact ⟨mul_nonneg (hs q.1).1.le h₀, mul_le_mul_of_nonneg_left h₁ (hs q.1).1.le⟩

private theorem measurable_lookup {i : ℕ} {V : Type*} [MeasurableSpace V] :
    Measurable (fun z : (Fin i → V) × Fin i => z.1 z.2) :=
  measurable_from_prod_countable_left fun j => measurable_pi_apply j

private abbrev RouteConfig (m n : ℕ) := (Agent m → Agent n) × (Agent n → ℝ)

private theorem measurable_mapEval {m n : ℕ} :
    Measurable (fun z : (Agent m → Agent n) × EvalQuery m => mapEval z.1 z.2) :=
  (measurable_lookup.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    measurable_snd.snd

private theorem measurable_amountScale {m n : ℕ} :
    Measurable (fun z : RouteConfig m n × Agent m => z.1.2 (z.1.1 z.2)) :=
  measurable_lookup.comp (measurable_fst.snd.prodMk
    (measurable_lookup.comp (measurable_fst.fst.prodMk measurable_snd)))

private theorem measurable_scaleCut {m n : ℕ} :
    Measurable (fun z : RouteConfig m n × CutQuery m => scaleCut z.1.2 z.1.1 z.2) := by
  have ho : Measurable (fun z : RouteConfig m n × CutQuery m => z.1.1 z.2.1) :=
    measurable_lookup.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have hscale : Measurable (fun z : RouteConfig m n × CutQuery m => z.1.2 (z.1.1 z.2.1)) :=
    measurable_amountScale.comp (measurable_fst.prodMk measurable_snd.fst)
  exact ho.prodMk (measurable_snd.snd.fst.prodMk (hscale.mul measurable_snd.snd.snd))

private theorem measurable_relabel {m n : ℕ} :
    Measurable (fun z : (Agent m → Agent n) × Division m => relabel z.1 z.2) := by
  refine Replay.measurable_prod_sigma (fun l => ?_)
  apply (Measurable.of_le_map (iInf_le
    (fun j => (inferInstance : MeasurableSpace (Fin j → Agent n × Interval)).map
      (Sigma.mk j)) l)).comp
  refine Measurable.of_eval fun j => ?_
  have hh : Measurable (fun z : (Agent m → Agent n) × (Fin l → Agent m × Interval) => z.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact (measurable_lookup.comp (measurable_fst.prodMk hh.fst)).prodMk hh.snd

private theorem measurable_liftReply {m n : ℕ} :
    Measurable (fun z : RouteConfig m n × QueryEvent m => liftReply z.1.2 z.1.1 z.2) := by
  apply Replay.measurable_prod_sum
  · let A := RouteConfig m n × (EvalQuery m × ℝ)
    have hreq : Measurable (fun z : A => mapEval z.1.1 z.2.1) :=
      measurable_mapEval.comp (measurable_fst.fst.prodMk measurable_snd.fst)
    have hscale : Measurable (fun z : A => z.1.2 (z.1.1 z.2.1.1)) :=
      measurable_amountScale.comp (measurable_fst.prodMk measurable_snd.fst.fst)
    exact measurable_inl.comp (hreq.prodMk (hscale.mul measurable_snd.snd))
  · have hreq : Measurable (fun z : RouteConfig m n × (CutQuery m × Point) =>
        scaleCut z.1.2 z.1.1 z.2.1) :=
      measurable_scaleCut.comp (measurable_fst.prodMk measurable_snd.fst)
    exact measurable_inr.comp (hreq.prodMk measurable_snd.snd)

private theorem measurable_prependMapped {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (map : A → B) (hmap : Measurable map) (entry : Log B) :
    Measurable (prependMapped map entry) := by
  have h : Measurable (fun z : Unit × Log A => prependMapped map entry z.2) := by
    refine Replay.measurable_prod_sigma (fun l => ?_)
    apply (Measurable.of_le_map (iInf_le
      (fun j => (inferInstance : MeasurableSpace (Fin j → B)).map (Sigma.mk j))
      (l + entry.1))).comp
    refine Measurable.of_eval (Fin.addCases (fun j => ?_) (fun j => ?_))
    · simpa only [prependMapped, Fin.append_left, Function.comp_def] using
        hmap.comp ((measurable_pi_apply j).comp
          (measurable_snd : Measurable (fun z : Unit × (Fin l → A) => z.2)))
    · simpa only [prependMapped, Fin.append_right] using
        (measurable_const : Measurable (fun _ : Unit × (Fin l → A) => entry.2 j))
  exact h.comp ((measurable_const (a := ())).prodMk measurable_id)

private theorem measurable_prependLifted {m n : ℕ} (scale : Agent n → ℝ)
    (owner : Agent m → Agent n) (entry : QueryHistory n) :
    Measurable (prependLifted scale owner entry) :=
  measurable_prependMapped _ ((@measurable_liftReply m n).comp
    ((measurable_const (a := (owner, scale))).prodMk measurable_id)) entry

private def inducedPolicy {m n : ℕ} (scale : Agent n → ℝ) (owner : Agent m → Agent n)
    (policy : CutPolicy n) (entry : QueryHistory n) : CutPolicy m where
  reply z := policy.reply
    (prependLifted scale owner entry z.1, scaleCut scale owner z.2)
  measurable_reply := policy.measurable_reply.comp
    (((measurable_prependLifted scale owner entry).comp measurable_fst).prodMk
      ((@measurable_scaleCut m n).comp
        ((measurable_const (a := (owner, scale))).prodMk measurable_snd)))

private theorem inducedPolicy_legal {m n : ℕ} {profile : Profile n} {localProfile : Profile m}
    {owner : Agent m → Agent n} {scale : Agent n → ℝ}
    (hs : ScaledPullback profile localProfile owner scale) {policy : CutPolicy n}
    (hp : policy.Legal profile) (entry : QueryHistory n) :
    (inducedPolicy scale owner policy entry).Legal localProfile := by
  intro h q hq
  have ha := hp (prependLifted scale owner entry h) (scaleCut scale owner q)
    (feasible_scaleCut hs q hq)
  rcases ha with ⟨hle, heq⟩
  refine ⟨hle, ?_⟩
  change (profile (owner q.1)).eval q.2.1 ((inducedPolicy scale owner policy entry).reply
    (h, q)) = scale (owner q.1) * q.2.2 at heq
  rw [normalizedEval hs, heq, mul_div_cancel_left₀ _ (hs q.1).1.ne']

private def mapStep {m n : ℕ} (config : RouteConfig m n) : Step m → Step n
  | .inl (.inl q) => .inl (.inl (mapEval config.1 q))
  | .inl (.inr q) => .inl (.inr (scaleCut config.2 config.1 q))
  | .inr (.inl u) => .inr (.inl u)
  | .inr (.inr D) => .inr (.inr (relabel config.1 D))

private theorem measurable_mapStep {m n : ℕ} :
    Measurable (fun z : RouteConfig m n × Step m => mapStep z.1 z.2) := by
  apply Replay.measurable_prod_sum <;> apply Replay.measurable_prod_sum
  · exact measurable_inl.comp (measurable_inl.comp ((@measurable_mapEval m n).comp
      (measurable_fst.fst.prodMk measurable_snd)))
  · exact measurable_inl.comp (measurable_inr.comp measurable_scaleCut)
  · exact measurable_inr.comp (measurable_inl.comp measurable_snd)
  · exact measurable_inr.comp (measurable_inr.comp ((@measurable_relabel m n).comp
      (measurable_fst.fst.prodMk measurable_snd)))

private abbrev RouteControl (X : Type*) (m n : ℕ) := (X × RouteConfig m n) × History m

private def receiveEval {m n : ℕ} (z : (RouteConfig m n × History m × ℝ) × Step m) :
    History m :=
  match z.2 with
  | .inl (.inl q) => z.1.2.1.push (.inl (q, z.1.2.2 / z.1.1.2 (z.1.1.1 q.1)))
  | _ => z.1.2.1

private theorem measurable_receiveEval {m n : ℕ} :
    Measurable (@receiveEval m n) := by
  apply Replay.measurable_prod_sum
  · apply Replay.measurable_prod_sum
    · let A := (RouteConfig m n × History m × ℝ) × EvalQuery m
      have hscale : Measurable (fun z : A => z.1.1.2 (z.1.1.1 z.2.1)) :=
        measurable_amountScale.comp (measurable_fst.fst.prodMk measurable_snd.fst)
      have hv : Measurable (fun z : A => z.1.2.2 / z.1.1.2 (z.1.1.1 z.2.1)) :=
        measurable_fst.snd.snd.div hscale
      exact Replay.measurable_historyPush.comp
        (measurable_fst.snd.fst.prodMk (measurable_inl.comp (measurable_snd.prodMk hv)))
    · exact measurable_fst.snd.fst
  · exact measurable_fst.snd.fst

private def receiveCut {m : ℕ} (z : (History m × Point) × Step m) : History m :=
  match z.2 with
  | .inl (.inr q) => z.1.1.push (.inr (.inl (q, z.1.2)))
  | _ => z.1.1

private theorem measurable_receiveCut {m : ℕ} :
    Measurable (@receiveCut m) := by
  apply Replay.measurable_prod_sum
  · apply Replay.measurable_prod_sum
    · exact measurable_fst.fst
    · exact Replay.measurable_historyPush.comp (measurable_fst.fst.prodMk
        (measurable_inr.comp (measurable_inl.comp (measurable_snd.prodMk measurable_fst.snd))))
  · exact measurable_fst.fst

private def routeReceive {X : Type*} {m n : ℕ} (family : X → Protocol m)
    (z : RouteControl X m n × Event n) : RouteControl X m n :=
  let u := z.1
  let act := (family u.1.1).next u.2
  (u.1, match z.2 with
    | .inl (_, v) => receiveEval ((u.1.2, u.2, v), act)
    | .inr (.inl (_, x)) => receiveCut ((u.2, x), act)
    | .inr (.inr x) => u.2.push (.inr (.inr x)))

private theorem measurable_routeReceive {X : Type*} [MeasurableSpace X] {m n : ℕ}
    (family : X → Protocol m)
    (hf : Measurable (fun z : X × History m => (family z.1).next z.2)) :
    Measurable (routeReceive (n := n) family) := by
  have hnext : Measurable (fun u : RouteControl X m n => (family u.1.1).next u.2) :=
    hf.comp (measurable_fst.fst.prodMk measurable_snd)
  apply Replay.measurable_prod_sum
  · exact measurable_fst.fst.prodMk (measurable_receiveEval.comp
      ((measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)).prodMk
        (hnext.comp measurable_fst)))
  · apply Replay.measurable_prod_sum
    · exact measurable_fst.fst.prodMk (measurable_receiveCut.comp
        ((measurable_fst.snd.prodMk measurable_snd.snd).prodMk (hnext.comp measurable_fst)))
    · exact measurable_fst.fst.prodMk (Replay.measurable_historyPush.comp
        (measurable_fst.snd.prodMk (measurable_inr.comp (measurable_inr.comp measurable_snd))))

private def routeEmit {X : Type*} {m n : ℕ} (family : X → Protocol m)
    (u : RouteControl X m n) : Step n :=
  mapStep u.1.2 ((family u.1.1).next u.2)

private theorem measurable_routeEmit {X : Type*} [MeasurableSpace X] {m n : ℕ}
    (family : X → Protocol m)
    (hf : Measurable (fun z : X × History m => (family z.1).next z.2)) :
    Measurable (routeEmit (n := n) family) :=
  measurable_mapStep.comp
    (measurable_fst.snd.prodMk (hf.comp (measurable_fst.fst.prodMk measurable_snd)))

private def route {X : Type*} [MeasurableSpace X] {m n : ℕ}
    (family : X → Protocol m) (hf : MeasurableFamily family) (z : RouteInput X m n) :
    Protocol n :=
  compile (routeReceive family) (routeEmit family)
    (measurable_routeReceive family hf) (measurable_routeEmit family hf)
    z.2.2.2.1 ((z.1, z.2.1, z.2.2.1), History.empty)

private theorem measurable_route {X : Type*} [MeasurableSpace X] {m n : ℕ}
    (family : X → Protocol m) (hf : MeasurableFamily family) :
    MeasurableFamily (route (n := n) family hf) := by
  have hsize : Measurable (fun h : History n => h.1) := by
    have h : Measurable (fun z : Unit × History n => z.2.1) :=
      Replay.measurable_prod_sigma (fun _ => measurable_const)
    exact h.comp ((measurable_const (a := ())).prodMk measurable_id)
  have hbase := hsize.comp
    (measurable_fst.snd.snd.snd : Measurable
      (fun z : RouteInput X m n × History n => z.1.2.2.2))
  have hstart : Measurable
      (fun z : RouteInput X m n × History n =>
        (((z.1.1, z.1.2.1, z.1.2.2.1), @History.empty m) : RouteControl X m n)) :=
    (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd.fst)).prodMk measurable_const
  exact (measurable_compile (routeReceive family) (routeEmit family)
    (measurable_routeReceive family hf) (measurable_routeEmit family hf)).comp
    ((hbase.prodMk hstart).prodMk measurable_snd)

private theorem route_scan_of_running {X : Type*} {m n : ℕ}
    (family : X → Protocol m) (input : X) (owner : Agent m → Agent n)
    (scale : Agent n → ℝ) (entry : History n)
    (hScale : ∀ i, 0 < scale (owner i))
    (localProfile : Profile m) (localPolicy : CutPolicy m) (seed : Seed)
    {t : ℕ} {h : History m} {tr : QueryHistory m} {d : ℕ}
    (ht : (family input).run localProfile localPolicy seed t = .running h tr d) :
    scan (routeReceive family) entry.1
      (((input, owner, scale), History.empty) : RouteControl X m n)
      (liftHistory scale owner entry h) = ((input, owner, scale), h) := by
  induction t generalizing h tr d with
  | zero =>
    change RunState.running History.empty QueryHistory.empty 0 = .running h tr d at ht
    cases ht
    rw [liftHistory_empty, scan_of_le _ _ _ _ le_rfl]
  | succ t ih =>
    change (family input).advance localProfile localPolicy seed
      ((family input).run localProfile localPolicy seed t) = .running h tr d at ht
    cases hrun : (family input).run localProfile localPolicy seed t with
    | returned hd D q => simp [hrun, Protocol.advance] at ht
    | running prev prevTr prevD =>
      have hscan := ih hrun
      have hlen : entry.1 ≤ (liftHistory scale owner entry prev).1 :=
        Nat.le_add_left _ _
      rw [hrun, Protocol.advance] at ht
      cases hnext : (family input).next prev with
      | inl q =>
        cases q with
        | inl e =>
          rw [hnext] at ht
          cases ht
          rw [liftHistory_push, scan_push _ _ _ _ _ hlen, hscan]
          simp [routeReceive, receiveEval, liftEvent, hnext,
            mul_div_cancel_left₀ _ (hScale e.1).ne']
        | inr q =>
          rw [hnext] at ht
          cases ht
          rw [liftHistory_push, scan_push _ _ _ _ _ hlen, hscan]
          simp [routeReceive, receiveCut, liftEvent, hnext]
      | inr action =>
        cases action with
        | inl u =>
          cases u
          rw [hnext] at ht
          cases ht
          rw [liftHistory_push, scan_push _ _ _ _ _ hlen, hscan]
          rfl
        | inr D =>
          simp [hnext] at ht

private theorem route_next_of_running {X : Type*} [MeasurableSpace X] {m n : ℕ}
    (family : X → Protocol m) (hf : MeasurableFamily family)
    (input : X) (owner : Agent m → Agent n) (scale : Agent n → ℝ) (entry : History n)
    (hScale : ∀ i, 0 < scale (owner i))
    (localProfile : Profile m) (localPolicy : CutPolicy m) (seed : Seed)
    {t : ℕ} {h : History m} {tr : QueryHistory m} {d : ℕ}
    (ht : (family input).run localProfile localPolicy seed t = .running h tr d) :
    (route family hf (input, owner, scale, entry)).next (liftHistory scale owner entry h) =
      mapStep (owner, scale) ((family input).next h) := by
  change routeEmit family (scan (routeReceive family) entry.1
    (((input, owner, scale), History.empty) : RouteControl X m n)
    (liftHistory scale owner entry h)) = _
  rw [route_scan_of_running family input owner scale entry hScale localProfile localPolicy seed ht]
  rfl

private theorem route_runFrom {X : Type*} [MeasurableSpace X] {m n : ℕ}
    (family : X → Protocol m) (hf : MeasurableFamily family)
    (input : X) (owner : Agent m → Agent n) (scale : Agent n → ℝ) (entry : History n)
    (profile : Profile n) (localProfile : Profile m) (policy : CutPolicy n)
    (entryQueries : QueryHistory n) (hs : ScaledPullback profile localProfile owner scale)
    (seed : Seed) (d t : ℕ) :
    (route family hf (input, owner, scale, entry)).runFrom profile policy seed
      (.running entry entryQueries d) t =
    Replay.offsetCursor d (liftState scale owner entry entryQueries
      ((family input).run localProfile (inducedPolicy scale owner policy entryQueries)
        (Replay.seedTail d seed) t)) := by
  let p := family input
  let localPolicy := inducedPolicy scale owner policy entryQueries
  let tail := Replay.seedTail d seed
  change (route family hf (input, owner, scale, entry)).runFrom profile policy seed
      (.running entry entryQueries d) t =
    Replay.offsetCursor d (liftState scale owner entry entryQueries
      (p.run localProfile localPolicy tail t))
  induction t with
  | zero =>
    change RunState.running entry entryQueries d =
      .running (liftHistory scale owner entry History.empty)
        (prependLifted scale owner entryQueries QueryHistory.empty) (d + 0)
    rw [liftHistory_empty, prependLifted_empty, Nat.add_zero]
  | succ t ih =>
    rw [Protocol.runFrom, ih]
    change (route family hf (input, owner, scale, entry)).advance profile policy seed
        (Replay.offsetCursor d (liftState scale owner entry entryQueries
          (p.run localProfile localPolicy tail t))) =
      Replay.offsetCursor d (liftState scale owner entry entryQueries
        (p.advance localProfile localPolicy tail (p.run localProfile localPolicy tail t)))
    cases hrun : p.run localProfile localPolicy tail t with
    | returned => rfl
    | running h tr cursor =>
      have hnext := route_next_of_running family hf input owner scale entry
        (fun i => (hs i).1) localProfile localPolicy tail hrun
      simp only [liftState, Replay.offsetCursor, Protocol.advance, hnext]
      cases hact : p.next h with
      | inl q =>
        cases q with
        | inl q =>
          simp only [show (family input).next h = .inl (.inl q) from hact, hact, mapStep,
            mapEval, liftState, Replay.offsetCursor, liftHistory_push, prependLifted_push,
            liftEvent, liftReply, physicalEval hs]
        | inr q =>
          simp only [show (family input).next h = .inl (.inr q) from hact, hact, mapStep,
            liftState, Replay.offsetCursor, liftHistory_push, prependLifted_push,
            liftEvent, liftReply, localPolicy, inducedPolicy]
      | inr action =>
        cases action with
        | inl u =>
          cases u
          simp only [show (family input).next h = .inr (.inl ()) from hact, hact, mapStep,
            liftState, Replay.offsetCursor, liftHistory_push, liftEvent, tail, Replay.seedTail,
            Nat.add_succ]
        | inr D =>
          simp only [show (family input).next h = .inr (.inr D) from hact, hact, mapStep,
            liftState, Replay.offsetCursor]
          congr 1
          exact Nat.add_comm _ _

/-- Replay a local call while charging its queries and keeping the full physical prefix. -/
theorem routed_family {X : Type*} [MeasurableSpace X] {m n : ℕ}
    (family : X → Protocol m) (hf : MeasurableFamily family) :
    ∃ route : RouteInput X m n → Protocol n, MeasurableFamily route ∧
      ∀ (input : X) (owner : Agent m → Agent n) (scale : Agent n → ℝ) (h : History n)
        (profile : Profile n) (localProfile : Profile m) (policy : CutPolicy n)
        (tr : QueryHistory n),
        ScaledPullback profile localProfile owner scale → policy.Legal profile →
        ∃ localPolicy : CutPolicy m, localPolicy.Legal localProfile ∧
          (∀ s q, localPolicy.reply (s, q) = policy.reply
            (prependLifted scale owner tr s, scaleCut scale owner q)) ∧
          (∀ seed d t,
            (route (input, owner, scale, h)).runFrom profile policy seed (.running h tr d) t =
            Replay.offsetCursor d (liftState scale owner h tr
              ((family input).run localProfile localPolicy (Replay.seedTail d seed) t))) ∧
          ((family input).Legal localProfile localPolicy →
            ∀ d seed t h' tr' d',
              (route (input, owner, scale, h)).runFrom profile policy seed (.running h tr d) t =
                .running h' tr' d' →
              match (route (input, owner, scale, h)).next h' with
              | .inl (.inl q) => q.2.1 ≤ q.2.2
              | .inl (.inr q) => q.Feasible profile
              | .inr _ => True) := by
  refine ⟨route family hf, measurable_route family hf, ?_⟩
  intro input owner scale h profile localProfile policy tr hs hp
  let localPolicy := inducedPolicy scale owner policy tr
  have hrun := route_runFrom family hf input owner scale h profile localProfile policy tr hs
  refine ⟨localPolicy, inducedPolicy_legal hs hp tr, fun _ _ => rfl, hrun, ?_⟩
  intro hlegal d seed t h' tr' d' hstate
  rw [hrun] at hstate
  cases hlocal : (family input).run localProfile localPolicy (Replay.seedTail d seed) t with
  | returned =>
    change Replay.offsetCursor d (liftState scale owner h tr
      ((family input).run localProfile localPolicy (Replay.seedTail d seed) t)) = _ at hstate
    rw [hlocal] at hstate
    simp [liftState, Replay.offsetCursor] at hstate
  | running hloc trloc dloc =>
    change Replay.offsetCursor d (liftState scale owner h tr
      ((family input).run localProfile localPolicy (Replay.seedTail d seed) t)) = _ at hstate
    rw [hlocal] at hstate
    cases hstate
    rw [route_next_of_running family hf input owner scale h (fun i => (hs i).1)
      localProfile localPolicy (Replay.seedTail d seed) hlocal]
    have hact := hlegal _ _ _ _ _ hlocal
    cases hstep : (family input).next hloc with
    | inl q =>
      cases q with
      | inl q =>
        rw [hstep] at hact
        exact hact
      | inr q =>
        rw [hstep] at hact
        exact feasible_scaleCut hs q hact
    | inr action =>
      cases action <;> trivial

/-- Decode the observed child history at a physical routed return. -/
theorem routedHistory {X : Type*} [MeasurableSpace X] {m n : ℕ}
    (family : X → Protocol m) (hm : MeasurableFamily family) :
    ∃ observe : RouteInput X m n × History n → History m, Measurable observe ∧
      ∀ (input : X) (owner : Agent m → Agent n) (scale : Agent n → ℝ)
        (entry : History n) (profile : Profile m) (policy : CutPolicy m) (seed : Seed)
        (t : ℕ) (h : History m) (D : Division m) (q : ℕ),
        (∀ i, 0 < scale (owner i)) →
        (family input).run profile policy seed t = .returned h D q →
        observe ((input, owner, scale, entry), liftHistory scale owner entry h) = h := by
  let observe (z : RouteInput X m n × History n) :=
    (scan (routeReceive family) z.1.2.2.2.1
      (((z.1.1,z.1.2.1,z.1.2.2.1),History.empty) : RouteControl X m n) z.2).2
  have hob : Measurable observe := by
    have hstart : Measurable (fun z : RouteInput X m n × History n =>
        (((z.1.1,z.1.2.1,z.1.2.2.1),History.empty) : RouteControl X m n)) :=
      (measurable_fst.fst.prodMk
        (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd.fst)).prodMk measurable_const
    have hsize : Measurable (fun h : History n => h.1) := by
      have h : Measurable (fun z : Unit × History n => z.2.1) :=
        Replay.measurable_prod_sigma (fun _ => measurable_const)
      exact h.comp ((measurable_const (a := ())).prodMk measurable_id)
    have hbase : Measurable (fun z : RouteInput X m n × History n => z.1.2.2.2.1) :=
      hsize.comp measurable_fst.snd.snd.snd
    exact measurable_snd.comp ((measurable_scan _ (measurable_routeReceive family hm)).comp
      ((hbase.prodMk hstart).prodMk measurable_snd))
  refine ⟨observe, hob, ?_⟩
  intro input owner scale entry profile policy seed t h D q hScale ht
  induction t with
  | zero => cases ht
  | succ t ih =>
    change (family input).advance profile policy seed
      ((family input).run profile policy seed t) = .returned h D q at ht
    cases hr : (family input).run profile policy seed t with
    | returned H A q' =>
      rw [hr,Protocol.advance] at ht
      cases ht
      exact ih hr
    | running H T d =>
      rw [hr,Protocol.advance] at ht
      cases he : (family input).next H with
      | inl u => cases u <;> simp [he] at ht
      | inr u =>
        cases u with
        | inl u => simp [he] at ht
        | inr A =>
          rw [he] at ht
          cases ht
          exact congrArg Prod.snd (route_scan_of_running family input owner scale entry hScale
            profile policy seed hr)

end FairDivision.Cake.Calls
