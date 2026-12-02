import FairDivision.Cake.Algorithms.QueryCap

/-! # Remove or resolve zero-total agents and normalize the positive ones -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake

open MeasureTheory Set Calls
open scoped ENNReal NNReal

def Normalized {k : ℕ} (profile : Profile k) : Prop := ∀ i, (profile i).total = 1

def CallSpec {k : ℕ} (p : Protocol k) (profile : Profile k) (Q : ℝ≥0∞)
    (accept : History k → Division k → Prop) : Prop :=
  ∀ policy : CutPolicy k, policy.Legal profile →
    p.Legal profile policy ∧
    (∀ᵐ seed ∂seedLaw, ∃ t h D q, p.run profile policy seed t = .returned h D q) ∧
    p.expectedQueries profile policy ≤ Q ∧
    ∀ seed t h D q, p.run profile policy seed t = .returned h D q → D.Complete ∧ accept h D

def WeightedSpec {k : ℕ} (kind : Kind) (w : Agent k → ℝ) (Q E : ℝ) (p : Protocol k) : Prop :=
  ∀ profile : Profile k, Normalized profile →
    CallSpec p profile (ENNReal.ofReal Q) fun h D =>
      (∀ i, match kind with
        | .cake => w i ≤ (profile i).measure.real (D.piece i)
        | .burntCake => (profile i).measure.real (D.piece i) ≤ w i) ∧
      (D.1 : ℝ) ≤ E ∧ D.BoundariesFromCuts h

def PaidAt {k : ℕ} (p : Protocol k) (profile : Profile k) (gap : ℕ) : Prop :=
  ∀ policy : CutPolicy k, policy.Legal profile →
    StartProgress p profile policy History.empty QueryHistory.empty gap

def equalWeights (m : ℕ) : Agent m → ℝ := fun _ => 1 / (m : ℝ)

namespace ZeroTotals

def IsNormalizedPullback {m n : ℕ} (μ : Profile n) (ν : Profile m)
    (owner : Agent m → Agent n) : Prop :=
  Normalized ν ∧ ScaledPullback μ ν owner (fun i => (μ i).total)

private def inverseTotal (μ : CakeMeasure) : NNReal := Real.toNNReal (μ.total⁻¹)

private def rescale (μ : CakeMeasure) : CakeMeasure :=
  ⟨inverseTotal μ • μ.measure, inferInstance, ⟨fun x => by rw [Measure.smul_apply]; simp⟩⟩

theorem normalized_agent (μ : CakeMeasure) (hpos : 0 < μ.total) :
    ∃ ν : CakeMeasure, ν.total = 1 ∧
      ∀ S : Set Point, ν.measure.real S = μ.measure.real S / μ.total := by
  have hscale (S : Set Point) :
      (rescale μ).measure.real S = μ.measure.real S / μ.total := by
    change (inverseTotal μ • μ.measure).real S = _
    have hnonneg : 0 ≤ μ.total⁻¹ := inv_nonneg.mpr measureReal_nonneg
    rw [measureReal_nnreal_smul_apply, inverseTotal, Real.coe_toNNReal _ hnonneg,
      div_eq_mul_inv, mul_comm]
  refine ⟨rescale μ, ?_, hscale⟩
  change (rescale μ).measure.real univ = 1
  rw [hscale]
  exact div_self hpos.ne'

private theorem zero_measureReal (μ : CakeMeasure) (h : μ.total = 0) (S : Set Point) :
    μ.measure.real S = 0 :=
  le_antisymm ((measureReal_mono (subset_univ S)).trans_eq h) measureReal_nonneg

private theorem relabel_complete {m n : ℕ} (owner : Agent m → Agent n) {D : Division m}
    (hD : D.Complete) : (relabel owner D).Complete :=
  hD

private theorem relabel_piece {m n : ℕ} (owner : Agent m ↪ Agent n) (D : Division m)
    (i : Agent m) : (relabel owner D).piece (owner i) = D.piece i := by
  ext x
  simp [Division.piece, relabel, owner.apply_eq_iff_eq]

private theorem relabel_piece_empty {m n : ℕ} (owner : Agent m → Agent n) (D : Division m)
    (i : Agent n) (hn : i ∉ range owner) : (relabel owner D).piece i = ∅ := by
  have hh (j : Fin D.1) : owner (D.2 j).1 ≠ i := fun he => hn ⟨_, he⟩
  simp [Division.piece, relabel, hh]

def totalEval {n : ℕ} (i : Agent n) : EvalQuery n := (i, 0, 1)

def totalPrefix {n : ℕ} (μ : Profile n) (h : History n) : Prop :=
  ∃ hn : n ≤ h.1, ∀ i : Agent n,
    h.2 (Fin.castLE hn i).rev = .inl (totalEval i, (μ i).total)

def Positive {n : ℕ} (μ : Profile n) := {i : Agent n // 0 < (μ i).total}

private def candidates {n : ℕ} (totals : Agent n → ℝ) : Finset (Agent n) :=
  Finset.univ.filter fun i => 0 < totals i

private theorem measurable_candidates {n : ℕ} :
    Measurable (@candidates n) := by
  apply measurable_finset_iff.2
  intro j
  apply measurableSet_setOfPred.1
  simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
  exact measurableSet_lt measurable_const (measurable_pi_apply j)

def survivorCount {n : ℕ} (kind : Kind) (μ : Profile n) : Option ℕ :=
  let U := candidates fun i => (μ i).total
  match kind with
  | .cake => if U.card = 0 then none else some U.card
  | .burntCake => if U.card = n then some n else none

def directOwner {n : ℕ} (kind : Kind) (μ : Profile n) (i : Agent n) : Prop :=
  match kind with
  | .cake => i.val = 0
  | .burntCake => (μ i).total = 0 ∧ ∀ j : Agent n, (μ j).total = 0 → i ≤ j

def onePiece {n : ℕ} (i : Agent n) : Division n := ⟨1, fun _ => (i, 0, 1, true, true)⟩

abbrev evalTranscript {n : ℕ} (μ : Profile n) : QueryHistory n :=
  ⟨n, fun i => .inl (totalEval i.rev, (μ i.rev).total)⟩

abbrev evalHistory {n : ℕ} (μ : Profile n) : History n :=
  ⟨n, fun i => .inl (totalEval i.rev, (μ i.rev).total)⟩

def Returned {n : ℕ} (p : Protocol n) (μ : Profile n) (policy : CutPolicy n)
    (seed : Seed) (D : Division n) (q : ℕ) : Prop :=
  ∃ t h, p.run μ policy seed t = .returned h D q

private def ZeroTotalsAt {n : ℕ} (kind : Kind) (Q E : ℕ → ℝ)
    (solver : ∀ m : ℕ, Protocol m) (p : Protocol n) (μ : Profile n)
    (policy : CutPolicy n) : Prop :=
    p.Legal μ policy ∧
    (∀ seed, p.run μ policy seed n = .running (evalHistory μ) (evalTranscript μ) 0) ∧
    (match survivorCount kind μ with
    | none => ∀ seed, ∃ i, directOwner kind μ i ∧ Returned p μ policy seed (onePiece i) n
    | some m => ∃ (owner : Agent m ↪ Agent n) (ν : Profile m) (localPolicy : CutPolicy m),
      (∀ i, (∃ j, owner j = i) ↔ 0 < (μ i).total) ∧
      IsNormalizedPullback μ ν owner ∧ localPolicy.Legal ν ∧
      (∀ h q, localPolicy.reply (h, q) = policy.reply
        (prependLifted (fun i => (μ i).total) owner (evalTranscript μ) h,
          scaleCut (fun i => (μ i).total) owner q)) ∧
      (∀ seed t, p.run μ policy seed (n + t) =
        liftState (fun i => (μ i).total) owner (evalHistory μ) (evalTranscript μ)
          ((solver m).run ν localPolicy seed t)) ∧
      (∀ seed, p.queryCost μ policy seed = (n : ℝ≥0∞) +
        (solver m).queryCost ν localPolicy seed) ∧
      ∀ seed D q, Returned p μ policy seed D q ↔ ∃ D' q',
        Returned (solver m) ν localPolicy seed D' q' ∧ D = relabel owner D' ∧ q = n + q') ∧
    (∀ᵐ seed ∂seedLaw, ∃ t h D q, p.run μ policy seed t = .returned h D q) ∧
    (∀ seed t h D q, p.run μ policy seed t = .returned h D q →
      totalPrefix μ h ∧ D.Complete ∧ D.Proportional kind μ ∧ D.BoundariesFromCuts h ∧
      match survivorCount kind μ with
      | none => q = n ∧ ∃ i, directOwner kind μ i ∧ D = onePiece i
      | some m => (D.1 : ℝ) ≤ E m) ∧
    p.expectedQueries μ policy ≤ (n : ℝ≥0∞) +
      (match survivorCount kind μ with | none => 0 | some m => ENNReal.ofReal (Q m))

def ZeroTotalsSpec {n : ℕ} (kind : Kind) (Q E : ℕ → ℝ)
    (solver : ∀ m : ℕ, Protocol m) (p : Protocol n) : Prop :=
  ∀ (μ : Profile n) (policy : CutPolicy n), policy.Legal μ →
    ZeroTotalsAt kind Q E solver p μ policy

private theorem measurable_sigmaMk {ι : Type*} {X : ι → Type*}
    [m : ∀ j, MeasurableSpace (X j)] (j : ι) : Measurable (@Sigma.mk ι X j) :=
  Measurable.of_le_map (iInf_le (fun k => (m k).map (Sigma.mk k)) j)

private abbrev Rows (n : ℕ) := Fin n → Event n

private def oldest {n : ℕ} (h : History n) : Rows n :=
  if hn : n ≤ h.1 then fun i => h.2 ⟨(h.1 - n) + i.val, by
    have := i.isLt
    omega⟩
  else fun _ => .inr (.inr 0)

private theorem measurable_oldest {n : ℕ} : Measurable (@oldest n) := by
  have h : Measurable (fun z : Unit × History n => oldest z.2) := by
    refine Replay.measurable_prod_sigma (fun m => ?_)
    by_cases hn : n ≤ m
    · refine Measurable.of_eval (fun j => ?_)
      simpa only [oldest, dite_eq_left hn, Function.comp_def] using
        ((measurable_pi_apply (⟨(m - n) + j.val, by have := j.isLt; omega⟩ : Fin m)).comp
          (measurable_snd : Measurable (Prod.snd : Unit × (Fin m → Event n) → _)))
    · simp only [oldest, dite_eq_right hn]
      exact measurable_const
  exact h.comp (((measurable_const (a := ())).prodMk measurable_id))

private theorem oldest_liftHistory {m n : ℕ} (owner : Agent m → Agent n) (scale : Agent n → ℝ)
    (entry : Rows n) (suffix : History m) :
    oldest (liftHistory scale owner ⟨n, entry⟩ suffix) = entry := by
  ext i
  have hn : n ≤ suffix.1 + n := Nat.le_add_left _ _
  have hIx : (⟨suffix.1 + n - n + i.val, by have := i.isLt; omega⟩ :
      Fin (suffix.1 + n)) = Fin.natAdd suffix.1 i := by
    apply Fin.ext
    simp
  simp only [oldest, show (liftHistory scale owner ⟨n, entry⟩ suffix).1 = suffix.1 + n from
    rfl, dite_eq_left hn]
  change Fin.append (liftEvent scale owner ∘ suffix.2) entry _ = _
  exact (congrArg (Fin.append (liftEvent scale owner ∘ suffix.2) entry) hIx).trans
    (Fin.append_right _ _ _)

private theorem hasCut_liftHistory {m n : ℕ} (owner : Agent m → Agent n) (scale : Agent n → ℝ)
    (entry : History n) {h : History m} {x : Point} (hx : h.HasCut x) :
    (liftHistory scale owner entry h).HasCut x := by
  obtain ⟨j, q, hj⟩ := hx
  refine ⟨Fin.castAdd entry.1 j, scaleCut scale owner q, ?_⟩
  change Fin.append (liftEvent scale owner ∘ h.2) entry.2 (Fin.castAdd entry.1 j) = _
  rw [Fin.append_left, Function.comp_apply, hj]
  rfl

private def replyReal {n : ℕ} : Event n → ℝ :=
  Sum.elim Prod.snd (fun _ => 0)

private theorem measurable_replyReal {n : ℕ} : Measurable (@replyReal n) :=
  measurable_snd.sumElim measurable_const

private def observedTotals {n : ℕ} (rows : Rows n) (i : Agent n) : ℝ :=
  replyReal (rows i.rev)

private theorem measurable_observedTotals {n : ℕ} : Measurable (@observedTotals n) :=
  Measurable.of_eval fun i => measurable_replyReal.comp (measurable_pi_apply i.rev)

private def directChoice {n : ℕ} (kind : Kind) (U : Finset (Agent n)) (hn : 0 < n) :
    Option (Agent n) :=
  match kind with
  | .cake => if U.card = 0 then some ⟨0, hn⟩ else none
  | .burntCake =>
      if h : (Finset.univ \ U).Nonempty then some ((Finset.univ \ U).min' h) else none

private def finish {n : ℕ} (kind : Kind) (hn : 0 < n)
    (children : (m : ℕ) → RouteInput Unit m n → Protocol n)
    (z : Finset (Agent n) × ((Agent n → ℝ) × (Rows n × History n))) : Step n :=
  let U := z.1
  match directChoice kind U hn with
  | some i => .inr (.inr (onePiece i))
  | none => (children U.card ((), U.orderEmbOfFin rfl, z.2.1,
      ⟨n, z.2.2.1⟩)).next z.2.2.2

private theorem measurable_finish {n : ℕ} (kind : Kind) (hn : 0 < n)
    (children : (m : ℕ) → RouteInput Unit m n → Protocol n)
    (hChildren : ∀ m, MeasurableFamily (children m)) :
    Measurable (finish kind hn children) := by
  apply measurable_from_prod_countable_right
  intro U
  cases he : directChoice kind U hn with
  | some i => simp [finish, he]
  | none =>
    simp only [finish, he]
    have hRows := measurable_sigmaMk (X := fun k => Fin k → Event n) n
    have hi : Measurable (fun z : (Agent n → ℝ) × (Rows n × History n) =>
        (((), U.orderEmbOfFin rfl, z.1, (⟨n,z.2.1⟩ : History n)) :
          RouteInput Unit U.card n)) :=
      measurable_const.prodMk (measurable_const.prodMk
        (measurable_fst.prodMk (hRows.comp measurable_snd.fst)))
    exact (hChildren _).comp (hi.prodMk measurable_snd.snd)

private def next {n : ℕ} (kind : Kind) (hn : 0 < n)
    (children : (m : ℕ) → RouteInput Unit m n → Protocol n)
    (h : History n) : Step n :=
  if ht : h.1 < n then .inl (.inl (totalEval ⟨h.1, ht⟩)) else
    let rows := oldest h
    let totals := observedTotals rows
    finish kind hn children (candidates totals, totals, rows, h)

private theorem measurable_next {n : ℕ} (kind : Kind) (hn : 0 < n)
    (children : (m : ℕ) → RouteInput Unit m n → Protocol n)
    (hChildren : ∀ m, MeasurableFamily (children m)) :
    Measurable (next kind hn children) := by
  have hm : Measurable (fun z : Unit × History n => next kind hn children z.2) := by
    refine Replay.measurable_prod_sigma (fun m => ?_)
    by_cases h : m < n
    · simp only [next, dite_eq_left h]
      exact measurable_const (a := (.inl (.inl (totalEval ⟨m, h⟩)) : Step n))
    · simp only [next, dite_eq_right h]
      have hH : Measurable (fun z : Unit × (Fin m → Event n) => (⟨m, z.2⟩ : History n)) :=
        (measurable_sigmaMk (X := fun k => Fin k → Event n) m).comp measurable_snd
      have hRows := measurable_oldest.comp hH
      have hTotals := measurable_observedTotals.comp hRows
      exact (measurable_finish kind hn children hChildren).comp
        ((measurable_candidates.comp hTotals).prodMk (hTotals.prodMk (hRows.prodMk hH)))
  exact hm.comp ((measurable_const (a := ())).prodMk measurable_id)

private def protocol {n : ℕ} (kind : Kind) (hn : 0 < n)
    (children : (m : ℕ) → RouteInput Unit m n → Protocol n)
    (hChildren : ∀ m, MeasurableFamily (children m)) : Protocol n :=
  ⟨next kind hn children, measurable_next kind hn children hChildren⟩

private theorem whole_eval {n : ℕ} (μ : Profile n) (i : Agent n) :
    (μ i).eval 0 1 = (μ i).total := by
  have h : Icc (0 : Point) 1 = (univ : Set Point) := by
    ext x
    change (0 : ℝ) ≤ x.val ∧ x.val ≤ 1 ↔ True
    exact iff_true_intro x.2
  simp only [CakeMeasure.eval, CakeMeasure.total, h]

private def readState {n : ℕ} (μ : Profile n) (t : ℕ) (ht : t ≤ n) : RunState n :=
  .running
    ⟨t, fun i => let j := Fin.castLE ht i.rev; .inl (totalEval j, (μ j).total)⟩
    ⟨t, fun i => let j := Fin.castLE ht i.rev; .inl (totalEval j, (μ j).total)⟩
    0

private theorem rev_prefix_cons {A : Type*} {n t : ℕ} (f : Agent n → A)
    (ht : t + 1 ≤ n) :
    (fun i : Fin (t + 1) => f (Fin.castLE ht i.rev)) =
      Fin.cons (f ⟨t, by omega⟩) (fun i : Fin t => f (Fin.castLE (by omega) i.rev)) := by
  funext i
  induction i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, Fin.rev_zero]
    congr 1
  | succ j =>
    rw [Fin.cons_succ, Fin.rev_succ]
    congr 1

private theorem reads_total_prefix {n : ℕ} (kind : Kind) (hn : 0 < n)
    (children : (m : ℕ) → RouteInput Unit m n → Protocol n)
    (hChildren : ∀ m, MeasurableFamily (children m)) (μ : Profile n)
    (policy : CutPolicy n) (seed : Seed) {t : ℕ} (ht : t ≤ n) :
    (protocol kind hn children hChildren).run μ policy seed t = readState μ t ht := by
  induction t with
  | zero =>
    change RunState.running History.empty QueryHistory.empty 0 = readState μ 0 ht
    unfold readState History.empty QueryHistory.empty
    congr 1 <;> exact Sigma.ext rfl (heq_of_eq (funext fun i => i.elim0))
  | succ t ih =>
    let p := protocol kind hn children hChildren
    have htn : t < n := ht
    change p.advance μ policy seed (p.run μ policy seed t) = readState μ (t+1) ht
    rw [ih htn.le]
    have hstep (h : History n) (hh : h.1 = t) :
        p.next h = .inl (.inl (totalEval ⟨t, htn⟩)) := by
      have hh' : h.1 < n := hh ▸ htn
      change next kind hn children h = _
      rw [next, dite_eq_left hh']
      simp [hh]
    dsimp only [readState, Protocol.advance]
    rw [hstep _ rfl]
    dsimp only
    have hR : (μ (totalEval ⟨t, htn⟩).1).eval (totalEval ⟨t, htn⟩).2.1
        (totalEval ⟨t, htn⟩).2.2 = (μ ⟨t, htn⟩).total := whole_eval μ ⟨t, htn⟩
    rw [hR]
    congr 1
    · change (⟨t+1, Fin.cons _
        (fun i : Fin t => (Sum.inl (totalEval (Fin.castLE htn.le i.rev),
          (μ (Fin.castLE htn.le i.rev)).total) : Event n))⟩ : History n) = _
      exact congrArg (Sigma.mk (t+1))
        (rev_prefix_cons (fun i => (Sum.inl (totalEval i, (μ i).total) : Event n)) ht).symm
    · change (⟨t+1, Fin.cons _
        (fun i : Fin t => (Sum.inl (totalEval (Fin.castLE htn.le i.rev),
          (μ (Fin.castLE htn.le i.rev)).total) : QueryEvent n))⟩ : QueryHistory n) = _
      exact congrArg (Sigma.mk (t+1))
        (rev_prefix_cons (fun i => (Sum.inl (totalEval i, (μ i).total) : QueryEvent n)) ht).symm

private theorem after_preprocess {n : ℕ} (kind : Kind) (hn : 0 < n)
    (children : (m : ℕ) → RouteInput Unit m n → Protocol n)
    (hChildren : ∀ m, MeasurableFamily (children m)) (μ : Profile n)
    (policy : CutPolicy n) (seed : Seed) :
    (protocol kind hn children hChildren).run μ policy seed n =
      .running (evalHistory μ) (evalTranscript μ) 0 := by
  rw [reads_total_prefix kind hn children hChildren μ policy seed le_rfl]
  rfl

private theorem seeded_run_add {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (a b : ℕ) :
    p.run profile policy seed (a+b) = p.runFrom profile policy seed
      (p.run profile policy seed a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change p.advance profile policy seed (p.run profile policy seed (a+b)) =
      p.advance profile policy seed (p.runFrom profile policy seed (p.run profile policy seed a) b)
    exact congrArg _ ih

private theorem oldest_evalHistory {n : ℕ} (μ : Profile n) :
    oldest (evalHistory μ) = (evalHistory μ).2 := by
  ext i
  simp [oldest, evalHistory]

private theorem observed_evalHistory {n : ℕ} (μ : Profile n) :
    observedTotals (evalHistory μ).2 = fun i => (μ i).total := by
  funext i
  change (μ ((i.rev).rev)).total = (μ i).total
  rw [Fin.rev_rev]

private theorem observed_lifted_eq {m n : ℕ} (μ : Profile n) (owner : Agent m → Agent n)
    (scale : Agent n → ℝ) (suffix : History m) :
    let h := liftHistory scale owner (evalHistory μ) suffix
    oldest h = (evalHistory μ).2 ∧ observedTotals (oldest h) = fun i => (μ i).total := by
  have he : oldest (liftHistory scale owner (evalHistory μ) suffix) = (evalHistory μ).2 :=
    oldest_liftHistory owner scale (evalHistory μ).2 suffix
  exact ⟨he, (congrArg observedTotals he).trans (observed_evalHistory μ)⟩

private theorem prefix_from_oldest {n : ℕ} (μ : Profile n) (h : History n)
    (hn : n ≤ h.1) (he : oldest h = (evalHistory μ).2) : totalPrefix μ h := by
  refine ⟨hn, fun i => ?_⟩
  have hi : (⟨h.1 - n + i.rev.val, by have := i.rev.isLt; omega⟩ : Fin h.1) =
      (Fin.castLE hn i).rev := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_castLE]
    have := i.isLt
    omega
  have hs := congrFun he i.rev
  rw [oldest, dite_eq_left hn] at hs
  change h.2 ⟨h.1 - n + i.rev.val, by have := i.rev.isLt; omega⟩ =
    .inl (totalEval i.rev.rev, (μ i.rev.rev).total) at hs
  exact (congrArg h.2 hi).symm.trans (by simpa only [Fin.rev_rev] using hs)

private def positiveRoster {n : ℕ} (μ : Profile n) : Finset (Agent n) :=
  candidates fun i => (μ i).total

private theorem mem_positiveRoster {n : ℕ} {μ : Profile n} {i : Agent n} :
    i ∈ positiveRoster μ ↔ 0 < (μ i).total := by
  simp [positiveRoster, candidates]

private theorem total_zero_of_not_mem {n : ℕ} {μ : Profile n} {i : Agent n}
    (h : i ∉ positiveRoster μ) : (μ i).total = 0 :=
  le_antisymm (le_of_not_gt (fun he => h (mem_positiveRoster.2 he))) measureReal_nonneg

private theorem roster_card_le {n : ℕ} (μ : Profile n) : (positiveRoster μ).card ≤ n := by
  simpa using Finset.card_le_univ (positiveRoster μ)

private theorem roster_card_all_iff {n : ℕ} (μ : Profile n) :
    (positiveRoster μ).card = n ↔ positiveRoster μ = Finset.univ := by
  simpa using (Finset.card_eq_iff_eq_univ (s := positiveRoster μ))

private theorem directCase {n : ℕ} (kind : Kind) (hn : 0 < n) (μ : Profile n) {i : Agent n}
    (h : directChoice kind (positiveRoster μ) hn = some i) :
    survivorCount kind μ = none ∧ directOwner kind μ i ∧
    (kind = .cake → ∀ j, (μ j).total = 0) := by
  let U := positiveRoster μ
  cases kind with
  | cake =>
    change (if U.card = 0 then some (⟨0, hn⟩ : Agent n) else none) = some i at h
    by_cases hz : U.card = 0
    · rw [ite_eq_left hz, Option.some.injEq] at h
      subst i
      refine ⟨ite_eq_left hz, rfl, fun _ j => total_zero_of_not_mem ?_⟩
      have hEmpty : U = ∅ := Finset.card_eq_zero.1 hz
      simp [← show U = positiveRoster μ from rfl, hEmpty]
    · simp [hz] at h
  | burntCake =>
    change (if he : (Finset.univ \ U).Nonempty then some ((Finset.univ \ U).min' he)
      else none) = some i at h
    by_cases hne : (Finset.univ \ U).Nonempty
    · rw [dite_eq_left hne, Option.some.injEq] at h
      subst i
      have heU : U ≠ Finset.univ := fun he => by simp [he] at hne
      have hnum := fun h => heU ((roster_card_all_iff μ).1 h)
      refine ⟨ite_eq_right hnum, ⟨total_zero_of_not_mem ?_, ?_⟩, by simp⟩
      · exact (Finset.mem_sdiff.1 ((Finset.univ \ U).min'_mem hne)).2
      · intro j hj
        apply (Finset.univ \ U).min'_le
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
          fun hjmem => (mem_positiveRoster.1 hjmem).ne' hj⟩
    · simp [hne] at h

private theorem solverCase {n : ℕ} (kind : Kind) (hn : 0 < n) (μ : Profile n)
    (h : directChoice kind (positiveRoster μ) hn = none) :
    survivorCount kind μ = some (positiveRoster μ).card ∧
    0 < (positiveRoster μ).card ∧ (kind = .burntCake → (positiveRoster μ).card = n) := by
  let U := positiveRoster μ
  cases kind with
  | cake =>
    change (if U.card = 0 then some (⟨0, hn⟩ : Agent n) else none) = none at h
    have hne : U.card ≠ 0 := by intro hz; simp [hz] at h
    exact ⟨ite_eq_right hne, Nat.pos_of_ne_zero hne, by simp⟩
  | burntCake =>
    change (if he : (Finset.univ \ U).Nonempty then some ((Finset.univ \ U).min' he)
      else none) = none at h
    have hEmpty : ¬(Finset.univ \ U).Nonempty := by intro hne; simp [hne] at h
    have hEq : U = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      by_contra hm
      exact hEmpty ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hm⟩⟩
    have hCard : U.card = n := (roster_card_all_iff μ).2 hEq
    change (if U.card = n then some n else none) = some U.card ∧
      0 < U.card ∧ (Kind.burntCake = .burntCake → U.card = n)
    rw [ite_eq_left hCard, hCard]
    exact ⟨rfl, hn, fun _ => rfl⟩

private theorem normalized_roster {n : ℕ} (μ : Profile n) :
    ∃ ν : Profile (positiveRoster μ).card,
      IsNormalizedPullback μ ν ((positiveRoster μ).orderEmbOfFin rfl) := by
  let U := positiveRoster μ
  let owner := U.orderEmbOfFin rfl
  have hpos (i : Agent U.card) : 0 < (μ (owner i)).total :=
    mem_positiveRoster.1 (U.orderEmbOfFin_mem rfl i)
  choose ν hNorm hScale using (fun i : Agent U.card => normalized_agent (μ (owner i)) (hpos i))
  exact ⟨ν, hNorm, fun i => ⟨hpos i, hScale i⟩⟩

private theorem range_roster {n : ℕ} (μ : Profile n) (i : Agent n) :
    (∃ j, (positiveRoster μ).orderEmbOfFin rfl j = i) ↔ 0 < (μ i).total := by
  change i ∈ range ((positiveRoster μ).orderEmbOfFin rfl) ↔ _
  rw [Finset.range_orderEmbOfFin]
  exact mem_positiveRoster

private theorem direct_allocation {n : ℕ} (kind : Kind) (μ : Profile n) (i : Agent n)
    (hOwner : directOwner kind μ i) (hcake : kind = .cake → ∀ j, (μ j).total = 0) :
    (onePiece i).Complete ∧ (onePiece i).Proportional kind μ ∧
      ∀ h : History n, (onePiece i).BoundariesFromCuts h := by
  have hwhole : Interval.points (0, 1, true, true) = univ := by
    ext x
    change (0 : ℝ) ≤ x.val ∧ x.val ≤ 1 ↔ True
    exact iff_true_intro x.2
  have hpiece (j : Agent n) : (onePiece i).piece j = if i = j then univ else ∅ := by
    change (⋃ _ : Fin 1, if i = j then Interval.points (0, 1, true, true) else ∅) = _
    rw [hwhole, iUnion_const]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change ∃! _ : Fin 1, x ∈ Interval.points (0, 1, true, true)
    refine ⟨0, ?_, fun j _ => Subsingleton.elim j 0⟩
    rw [hwhole]
    trivial
  · intro j
    cases kind with
    | cake =>
      have hz := hcake rfl j
      simp [hz]
    | burntCake =>
      change (μ j).measure.real ((onePiece i).piece j) ≤ (μ j).total / n
      by_cases he : i = j
      · subst j
        rw [hpiece, ite_eq_left rfl, show (μ i).measure.real univ = (μ i).total from rfl, hOwner.1]
        simp
      · rw [hpiece, ite_eq_right he, measureReal_empty]
        exact div_nonneg measureReal_nonneg (Nat.cast_nonneg n)
  · intro h j x _ _ hx
    rw [hpiece] at hx
    split at hx <;> simp at hx

private theorem sound_relabel {m n : ℕ} (kind : Kind) (μ : Profile n) (ν : Profile m)
    (owner : Agent m ↪ Agent n) (hImage : ∀ i, (∃ j, owner j = i) ↔ 0 < (μ i).total)
    (hScale : IsNormalizedPullback μ ν owner) (hmn : m ≤ n)
    (hburnt : kind = .burntCake → m = n) (D : Division m)
    (hD : ∀ i, match kind with
      | .cake => equalWeights m i ≤ (ν i).measure.real (D.piece i)
      | .burntCake => (ν i).measure.real (D.piece i) ≤ equalWeights m i) :
    (relabel owner D).Proportional kind μ := by
  intro i
  by_cases h : ∃ j, owner j = i
  · obtain ⟨j, rfl⟩ := h
    have hs := (hScale.2 j).1
    have hr := (hScale.2 j).2 (D.piece j)
    have hm : 0 < (m : ℝ) := by
      exact_mod_cast (show 0 < m from Nat.zero_lt_of_lt j.isLt)
    cases kind with
    | cake =>
      change (μ (owner j)).total / n ≤ (μ (owner j)).measure.real ((relabel owner D).piece (owner j))
      have hdiv : (1 : ℝ) / (n : ℝ) ≤ 1 / (m : ℝ) :=
        one_div_le_one_div_of_le hm (by exact_mod_cast hmn)
      have hj : (1 : ℝ) / (m : ℝ) ≤ (ν j).measure.real (D.piece j) := hD j
      rw [hr] at hj
      rw [relabel_piece owner D j]
      calc
        (μ (owner j)).total / n = (1 / (n : ℝ)) * (μ (owner j)).total := by ring
        _ ≤ _ := (le_div_iff₀ hs).1 (hdiv.trans hj)
    | burntCake =>
      have he := hburnt rfl
      have hj : (ν j).measure.real (D.piece j) ≤ 1 / (m : ℝ) := hD j
      rw [hr] at hj
      change (μ (owner j)).measure.real ((relabel owner D).piece (owner j)) ≤
        (μ (owner j)).total / n
      rw [relabel_piece owner D j]
      calc
        _ ≤ (1 / (m : ℝ)) * (μ (owner j)).total := (div_le_iff₀ hs).1 hj
        _ = (μ (owner j)).total / n := by
          rw [show (m : ℝ) = (n : ℝ) from congrArg (fun k : ℕ => (k : ℝ)) he]
          ring
  · have hzero : (μ i).total = 0 :=
      le_antisymm (le_of_not_gt (fun hp => h ((hImage i).2 hp))) measureReal_nonneg
    have hempty := relabel_piece_empty owner D i h
    cases kind <;> change _ ≤ _ <;> simp [hempty, hzero]

private theorem relabel_boundaries {m n : ℕ} (μ : Profile n) (owner : Agent m ↪ Agent n)
    (D : Division m) (h : History m) (hD : D.BoundariesFromCuts h) :
    (relabel owner D).BoundariesFromCuts
      (liftHistory (fun i => (μ i).total) owner (evalHistory μ) h) := by
  intro i x hL hR hx
  by_cases he : ∃ j, owner j = i
  · obtain ⟨j, rfl⟩ := he
    rw [relabel_piece owner D j] at hx
    exact hasCut_liftHistory owner _ _ (hD j x hL hR hx)
  · rw [relabel_piece_empty owner D i he] at hx
    simp at hx

private def childCall {n : ℕ} (children : (m : ℕ) → RouteInput Unit m n → Protocol n)
    (μ : Profile n) : Protocol n :=
  children (positiveRoster μ).card
    ((), (positiveRoster μ).orderEmbOfFin rfl, fun i => (μ i).total, evalHistory μ)

private theorem next_after_preprocess {n : ℕ} (kind : Kind) (hn : 0 < n)
    (children : (m : ℕ) → RouteInput Unit m n → Protocol n)
    (hChildren : ∀ m, MeasurableFamily (children m)) (μ : Profile n) {h : History n}
    (hlen : n ≤ h.1) (hrows : oldest h = (evalHistory μ).2) :
    (protocol kind hn children hChildren).next h =
      match directChoice kind (positiveRoster μ) hn with
      | some i => .inr (.inr (onePiece i))
      | none => (childCall children μ).next h := by
  have hlt : ¬h.1 < n := not_lt_of_ge hlen
  change next kind hn children h = _
  rw [next, dite_eq_right hlt]
  let g (rows : Rows n) (totals : Agent n → ℝ) :=
    finish kind hn children (candidates totals, totals, rows, h)
  change g (oldest h) (observedTotals (oldest h)) = _
  rw [hrows, show observedTotals (evalHistory μ).2 = fun j => (μ j).total from
    observed_evalHistory μ]
  rfl

private theorem direct_return {n : ℕ} (kind : Kind) (hn : 0 < n)
    (children : (m : ℕ) → RouteInput Unit m n → Protocol n)
    (hChildren : ∀ m, MeasurableFamily (children m)) (μ : Profile n)
    (policy : CutPolicy n) (seed : Seed) {i : Agent n}
    (hd : directChoice kind (positiveRoster μ) hn = some i) :
    (protocol kind hn children hChildren).run μ policy seed (n+1) =
      .returned (evalHistory μ) (onePiece i) n := by
  let p := protocol kind hn children hChildren
  change p.advance μ policy seed (p.run μ policy seed n) = _
  rw [after_preprocess kind hn children hChildren μ policy seed, Protocol.advance,
    next_after_preprocess kind hn children hChildren μ (by exact Nat.le_refl n)
      (oldest_evalHistory μ), hd]

private theorem physical_suffix_of_child {n : ℕ} (kind : Kind) (hn : 0 < n)
    (children : (m : ℕ) → RouteInput Unit m n → Protocol n)
    (hChildren : ∀ m, MeasurableFamily (children m)) (μ : Profile n)
    (policy : CutPolicy n) (seed : Seed)
    (hd : directChoice kind (positiveRoster μ) hn = none)
    (solver : ∀ m : ℕ, Protocol m) (ν : Profile (positiveRoster μ).card)
    (localPolicy : CutPolicy (positiveRoster μ).card)
    (hReplay : ∀ t, (childCall children μ).runFrom μ policy seed
        (.running (evalHistory μ) (evalTranscript μ) 0) t =
      liftState (fun i => (μ i).total) ((positiveRoster μ).orderEmbOfFin rfl)
        (evalHistory μ) (evalTranscript μ) ((solver _).run ν localPolicy seed t)) :
    ∀ t, (protocol kind hn children hChildren).run μ policy seed (n+t) =
      liftState (fun i => (μ i).total) ((positiveRoster μ).orderEmbOfFin rfl)
        (evalHistory μ) (evalTranscript μ) ((solver _).run ν localPolicy seed t) := by
  let p := protocol kind hn children hChildren
  let c := childCall children μ
  let entry := RunState.running (evalHistory μ) (evalTranscript μ) 0
  have hSame (t : ℕ) : p.run μ policy seed (n+t) = c.runFrom μ policy seed entry t := by
    induction t with
    | zero => exact after_preprocess kind hn children hChildren μ policy seed
    | succ t ih =>
      change p.advance μ policy seed (p.run μ policy seed (n+t)) =
        c.advance μ policy seed (c.runFrom μ policy seed entry t)
      rw [ih]
      cases ht : (solver _).run ν localPolicy seed t with
      | returned =>
        have hr := hReplay t
        rw [ht] at hr
        rw [hr]
        rfl
      | running hist tr d =>
        have hr := hReplay t
        rw [ht] at hr
        rw [hr]
        simp only [liftState, Protocol.advance]
        have hrows := (observed_lifted_eq μ ((positiveRoster μ).orderEmbOfFin rfl)
          (fun i => (μ i).total) hist).1
        have hlen : n ≤ (liftHistory (fun i => (μ i).total)
          ((positiveRoster μ).orderEmbOfFin rfl) (evalHistory μ) hist).1 :=
          Nat.le_add_left _ _
        have hnext := next_after_preprocess kind hn children hChildren μ hlen hrows
        rw [hd] at hnext
        rw [show p.next _ = c.next _ from hnext]
  exact fun t => (hSame t).trans (hReplay t)

private theorem queryCost_of_exact_tail {m n : ℕ} (p : Protocol n) (μ : Profile n)
    (policy : CutPolicy n) (seed : Seed) (solver : Protocol m) (ν : Profile m)
    (localPolicy : CutPolicy m) (offset : ℕ)
    (hcount : ∀ t, (p.run μ policy seed (offset+t)).queryCount =
      offset + (solver.run ν localPolicy seed t).queryCount) :
    p.queryCost μ policy seed = (offset : ℝ≥0∞) + solver.queryCost ν localPolicy seed := by
  simp only [Protocol.queryCost, ENNReal.add_iSup, ← Nat.cast_add]
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun t => ?_)
  · have hmon := Replay.monotone_queryCount_runFrom p μ policy seed
      (.running History.empty QueryHistory.empty 0) (Nat.le_add_left t offset)
    change (p.run μ policy seed t).queryCount ≤ (p.run μ policy seed (offset + t)).queryCount
      at hmon
    rw [hcount] at hmon
    exact le_trans (by exact_mod_cast hmon) (le_iSup _ t)
  · rw [← hcount]
    exact le_iSup (fun k : ℕ => ((p.run μ policy seed k).queryCount : ℝ≥0∞)) (offset+t)

private theorem liftCount {m n : ℕ} (μ : Profile n) (owner : Agent m → Agent n) (u : RunState m) :
    (liftState (fun i => (μ i).total) owner (evalHistory μ) (evalTranscript μ) u).queryCount =
      n + u.queryCount := by
  cases u with
  | running h tr d =>
    change tr.1 + n = n + tr.1
    exact Nat.add_comm _ _
  | returned => rfl

private theorem offset_zero {n : ℕ} (u : RunState n) : Replay.offsetCursor 0 u = u := by
  cases u <;> simp [Replay.offsetCursor]

private theorem seedTail_zero (seed : Seed) : Replay.seedTail 0 seed = seed := by
  funext i
  simp [Replay.seedTail]

private instance : IsProbabilityMeasure seedLaw := by
  unfold seedLaw
  infer_instance

private def ProgressAt {n : ℕ} (p : Protocol n) (μ : Profile n) (policy : CutPolicy n)
    (gap : ℕ) : Prop :=
  ∀ seed t h (tr : QueryHistory n) d, p.run μ policy seed t = .running h tr d →
    ∃ u ≤ gap + 1, tr.1 < (p.run μ policy seed (t + u)).queryCount ∨
      ∃ h' D q', p.run μ policy seed (t + u) = .returned h' D q'

section EvaluationPrefix

variable {n : ℕ} {kind : Kind} {hn : 0 < n}
  {children : (m : ℕ) → RouteInput Unit m n → Protocol n}
  {hChildren : ∀ m, MeasurableFamily (children m)}
  {μ : Profile n} {policy : CutPolicy n} {seed : Seed}

private theorem eval_prefix_legal {t : ℕ} (ht : t < n)
    {h : History n} {tr : QueryHistory n} {d : ℕ}
    (hr : (protocol kind hn children hChildren).run μ policy seed t = .running h tr d) :
    Fallback.LegalStep μ ((protocol kind hn children hChildren).next h) := by
  rw [reads_total_prefix kind hn children hChildren μ policy seed ht.le] at hr
  cases hr
  change Fallback.LegalStep μ (next kind hn children _)
  rw [next, dite_eq_left ht]
  change (0 : ℝ) ≤ 1
  norm_num

private theorem eval_prefix_progress {t : ℕ} (ht : t < n)
    {h : History n} {tr : QueryHistory n} {d : ℕ}
    (hr : (protocol kind hn children hChildren).run μ policy seed t = .running h tr d) :
    tr.1 < ((protocol kind hn children hChildren).run μ policy seed (t+1)).queryCount := by
  rw [reads_total_prefix kind hn children hChildren μ policy seed ht.le] at hr
  cases hr
  rw [reads_total_prefix kind hn children hChildren μ policy seed ht]
  exact Nat.lt_succ_self t

private theorem running_before_or_at {t : ℕ} (ht : t ≤ n) {h : History n}
    {D : Division n} {q : ℕ}
    (hr : (protocol kind hn children hChildren).run μ policy seed t = .returned h D q) :
    False := by
  rw [reads_total_prefix kind hn children hChildren μ policy seed ht] at hr
  cases hr

private theorem return_time_le {t : ℕ} {h : History n} {D : Division n} {q : ℕ}
    (hr : (protocol kind hn children hChildren).run μ policy seed t = .returned h D q) :
    n + 1 ≤ t := by
  by_contra! hlt
  exact running_before_or_at (by omega) hr

end EvaluationPrefix

private theorem direct_branch {n : ℕ} (kind : Kind) (hn : 0 < n)
    (children : (m : ℕ) → RouteInput Unit m n → Protocol n)
    (hChildren : ∀ m, MeasurableFamily (children m)) (μ : Profile n)
    (policy : CutPolicy n) (Q E : ℕ → ℝ) (solver : ∀ m : ℕ, Protocol m)
    {i : Agent n} (hd : directChoice kind (positiveRoster μ) hn = some i) :
    let p := protocol kind hn children hChildren
    ZeroTotalsAt kind Q E solver p μ policy ∧ ∀ gap, ProgressAt p μ policy gap := by
  let p := protocol kind hn children hChildren
  have hr := fun seed => direct_return kind hn children hChildren μ policy seed hd
  obtain ⟨hCase, hOwner, hCake⟩ := directCase kind hn μ hd
  obtain ⟨hD, hProp, hBoundary⟩ := direct_allocation kind μ i hOwner hCake
  have habs (seed : Seed) {t : ℕ} (ht : n+1 ≤ t) :
      p.run μ policy seed t = .returned (evalHistory μ) (onePiece i) n :=
    Replay.runFrom_return_absorbing p μ policy seed _ (hr seed) ht
  constructor
  · change ZeroTotalsAt kind Q E solver p μ policy
    unfold ZeroTotalsAt
    rw [hCase]
    refine ⟨?_, after_preprocess kind hn children hChildren μ policy, ?_, ?_, ?_, ?_⟩
    · intro seed t h tr d ht
      by_cases hlt : t < n
      · exact eval_prefix_legal hlt ht
      · have he : t = n := by
          by_contra hne
          rw [habs seed (by omega)] at ht
          cases ht
        subst t
        rw [after_preprocess kind hn children hChildren μ policy seed] at ht
        cases ht
        change Fallback.LegalStep μ (p.next (evalHistory μ))
        rw [next_after_preprocess kind hn children hChildren μ le_rfl (oldest_evalHistory μ), hd]
        trivial
    · exact fun seed => ⟨i, hOwner, n+1, evalHistory μ, hr seed⟩
    · exact Filter.Eventually.of_forall fun seed => ⟨n+1, evalHistory μ, onePiece i, n, hr seed⟩
    · intro seed t h D q ht
      have hge := return_time_le ht
      have hh := (habs seed hge).symm.trans ht
      cases hh
      exact ⟨prefix_from_oldest μ (evalHistory μ) le_rfl (oldest_evalHistory μ),
        hD, hProp, hBoundary _, rfl, i, hOwner, rfl⟩
    · have hc : p.queryCost μ policy = fun _ => (n : ℝ≥0∞) := by
        funext seed
        exact Replay.queryCost_of_return p μ policy seed (hr seed)
      simp [Protocol.expectedQueries, hc]
  · intro gap seed t h tr d ht
    by_cases hlt : t < n
    · exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), Or.inl (eval_prefix_progress hlt ht)⟩
    · have he : t = n := by
        by_contra hne
        rw [habs seed (by omega)] at ht
        cases ht
      subst t
      exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), Or.inr ⟨_, _, _, hr seed⟩⟩

private theorem solver_branch {n : ℕ} (kind : Kind) (hn : 0 < n)
    (children : (m : ℕ) → RouteInput Unit m n → Protocol n)
    (hChildren : ∀ m, MeasurableFamily (children m)) (μ : Profile n)
    (policy : CutPolicy n) (Q E : ℕ → ℝ) (solver : ∀ m : ℕ, Protocol m)
    (hs : ∀ m, 0 < m → WeightedSpec kind (equalWeights m) (Q m) (E m) (solver m))
    (hd : directChoice kind (positiveRoster μ) hn = none)
    (ν : Profile (positiveRoster μ).card) (localPolicy : CutPolicy (positiveRoster μ).card)
    (hNorm : IsNormalizedPullback μ ν ((positiveRoster μ).orderEmbOfFin rfl))
    (hPolicy : localPolicy.Legal ν)
    (hReply : ∀ s q, localPolicy.reply (s,q) = policy.reply
      (prependLifted (fun i => (μ i).total) ((positiveRoster μ).orderEmbOfFin rfl)
        (evalTranscript μ) s, scaleCut (fun i => (μ i).total)
        ((positiveRoster μ).orderEmbOfFin rfl) q))
    (hReplay : ∀ seed t, (childCall children μ).runFrom μ policy seed
        (.running (evalHistory μ) (evalTranscript μ) 0) t =
      liftState (fun i => (μ i).total) ((positiveRoster μ).orderEmbOfFin rfl)
        (evalHistory μ) (evalTranscript μ) ((solver _).run ν localPolicy seed t))
    (hReach : (solver _).Legal ν localPolicy →
      ∀ seed t h tr d, (childCall children μ).runFrom μ policy seed
          (.running (evalHistory μ) (evalTranscript μ) 0) t = .running h tr d →
        Fallback.LegalStep μ ((childCall children μ).next h)) :
    let p := protocol kind hn children hChildren
    ZeroTotalsAt kind Q E solver p μ policy ∧
      ∀ gap, PaidAt (solver (positiveRoster μ).card) ν gap → ProgressAt p μ policy gap := by
  let p := protocol kind hn children hChildren
  let m := (positiveRoster μ).card
  let owner := ((positiveRoster μ).orderEmbOfFin rfl).toEmbedding
  obtain ⟨hCase, hm, hburnt⟩ := solverCase kind hn μ hd
  obtain ⟨hLegal, hTerm, hCost, hSound⟩ := hs m hm ν hNorm.1 localPolicy hPolicy
  let lift := liftState (fun i => (μ i).total) owner (evalHistory μ) (evalTranscript μ)
  have hTrace (seed : Seed) (t : ℕ) :
      p.run μ policy seed (n+t) = lift ((solver m).run ν localPolicy seed t) :=
    physical_suffix_of_child kind hn children hChildren μ policy seed hd solver ν localPolicy
      (hReplay seed) t
  have hUniformCost (seed : Seed) :
      p.queryCost μ policy seed = (n : ℝ≥0∞) + (solver m).queryCost ν localPolicy seed := by
    apply queryCost_of_exact_tail p μ policy seed (solver m) ν localPolicy n
    intro t
    rw [hTrace]
    exact liftCount μ owner _
  constructor
  · change ZeroTotalsAt kind Q E solver p μ policy
    unfold ZeroTotalsAt
    rw [hCase]
    refine ⟨?_, after_preprocess kind hn children hChildren μ policy, ?_, ?_, ?_, ?_⟩
    · intro seed t h tr d ht
      by_cases hlt : t < n
      · exact eval_prefix_legal hlt ht
      · have hge : n ≤ t := Nat.le_of_not_gt hlt
        let j := t-n
        have hcut : t = n+j := (Nat.add_sub_of_le hge).symm
        rw [hcut, hTrace] at ht
        have hc : (childCall children μ).runFrom μ policy seed
            (.running (evalHistory μ) (evalTranscript μ) 0) j = .running h tr d :=
          (hReplay seed j).trans ht
        have hlocal := hReach hLegal seed j h tr d hc
        cases hstate : (solver m).run ν localPolicy seed j with
        | returned =>
          rw [hstate] at ht
          cases ht
        | running hloc trloc dloc =>
          rw [hstate] at ht
          cases ht
          have hrows := (observed_lifted_eq μ owner (fun i => (μ i).total) hloc).1
          have hlen : n ≤ (liftHistory (fun i => (μ i).total) owner (evalHistory μ) hloc).1 :=
            Nat.le_add_left _ _
          change Fallback.LegalStep μ (p.next
            (liftHistory (fun i => (μ i).total) owner (evalHistory μ) hloc))
          rw [next_after_preprocess kind hn children hChildren μ hlen hrows, hd]
          exact hlocal
    · refine ⟨owner, ν, localPolicy, range_roster μ, hNorm, hPolicy, hReply, hTrace,
        hUniformCost, ?_⟩
      intro seed D q
      constructor
      · rintro ⟨t, h, ht⟩
        have hge : n ≤ t := le_trans (Nat.le_succ _) (return_time_le ht)
        let j := t-n
        rw [show t = n+j from (Nat.add_sub_of_le hge).symm, hTrace] at ht
        cases hstate : (solver m).run ν localPolicy seed j with
        | running =>
          rw [hstate] at ht
          cases ht
        | returned hloc Dloc qloc =>
          rw [hstate] at ht
          cases ht
          exact ⟨Dloc, qloc, ⟨j, hloc,hstate⟩, rfl, rfl⟩
      · rintro ⟨Dloc, qloc, ⟨t,hloc,ht⟩, rfl, rfl⟩
        refine ⟨n+t, liftHistory (fun i => (μ i).total) owner (evalHistory μ) hloc, ?_⟩
        rw [hTrace, ht]
        rfl
    · filter_upwards [hTerm] with seed hT
      obtain ⟨t,h,D,q,ht⟩ := hT
      refine ⟨n+t, liftHistory (fun i => (μ i).total) owner (evalHistory μ) h,
        relabel owner D, n+q, ?_⟩
      rw [hTrace, ht]
      rfl
    · intro seed t h D q ht
      have hge : n ≤ t := le_trans (Nat.le_succ _) (return_time_le ht)
      let j := t-n
      rw [show t = n+j from (Nat.add_sub_of_le hge).symm, hTrace] at ht
      cases hstate : (solver m).run ν localPolicy seed j with
      | running =>
        rw [hstate] at ht
        cases ht
      | returned hloc Dloc qloc =>
        rw [hstate] at ht
        cases ht
        obtain ⟨hD, hMeet, hE, hCuts⟩ := hSound seed j hloc Dloc qloc hstate
        have hrows := (observed_lifted_eq μ owner (fun i => (μ i).total) hloc).1
        refine ⟨prefix_from_oldest μ _ (Nat.le_add_left _ _) hrows,
          relabel_complete owner hD, ?_, relabel_boundaries μ owner Dloc hloc hCuts, hE⟩
        exact sound_relabel kind μ ν owner (range_roster μ) hNorm (roster_card_le μ) hburnt
          Dloc (fun i => by cases kind <;> exact hMeet i)
    · change (∫⁻ seed, p.queryCost μ policy seed ∂seedLaw) ≤ _
      simp_rw [hUniformCost]
      rw [lintegral_add_left (measurable_const (a := (n : ℝ≥0∞))), lintegral_const,
        measure_univ, mul_one]
      exact add_le_add le_rfl hCost
  · intro gap hgap seed t h tr d ht
    by_cases hlt : t < n
    · exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), Or.inl (eval_prefix_progress hlt ht)⟩
    · have hge : n ≤ t := Nat.le_of_not_gt hlt
      let j := t-n
      have hcut : t = n+j := (Nat.add_sub_of_le hge).symm
      rw [hcut, hTrace] at ht
      cases hstate : (solver m).run ν localPolicy seed j with
      | returned =>
        rw [hstate] at ht
        cases ht
      | running hloc trloc dloc =>
        rw [hstate] at ht
        cases ht
        obtain ⟨u, hu, hpay | ⟨hout, D, q, hret⟩⟩ :=
          hgap localPolicy hPolicy seed j hloc trloc _ hstate
        · refine ⟨u, hu, Or.inl ?_⟩
          rw [hcut, Nat.add_assoc, hTrace]
          change trloc.1 + n < (lift ((solver m).run ν localPolicy seed (j+u))).queryCount
          rw [show (lift ((solver m).run ν localPolicy seed (j+u))).queryCount =
              n + ((solver m).run ν localPolicy seed (j+u)).queryCount from
            liftCount μ owner _]
          have h' : trloc.1 < ((solver m).run ν localPolicy seed (j+u)).queryCount := hpay
          omega
        · refine ⟨u, hu, Or.inr ⟨liftHistory (fun i => (μ i).total) owner (evalHistory μ) hout,
            relabel owner D, n+q, ?_⟩⟩
          rw [hcut, Nat.add_assoc, hTrace]
          have hret' : (solver m).run ν localPolicy seed (j+u) = .returned hout D q := hret
          rw [hret']
          rfl

private theorem reduction {n : ℕ} (kind : Kind) (Q E : ℕ → ℝ)
    (solver : ∀ m : ℕ, Protocol m)
    (hs : ∀ m, 0 < m → WeightedSpec kind (equalWeights m) (Q m) (E m) (solver m))
    (hn : 0 < n) :
    ∃ p : Protocol n, ZeroTotalsSpec kind Q E solver p ∧
      ∀ (gap : ℕ → ℕ),
        (∀ m, 0 < m → ∀ ν : Profile m, Normalized ν → PaidAt (solver m) ν (gap m)) →
          Fallback.PaidProgress p ((Finset.range (n + 1)).sup gap) := by
  have hFamily (m : ℕ) : MeasurableFamily (fun _ : Unit => solver m) :=
    (solver m).measurable_next.comp measurable_snd
  choose children hChildren hChild using
    fun m : ℕ => routed_family (n := n) (fun _ : Unit => solver m) (hFamily m)
  let p := protocol kind hn children hChildren
  have hProfile (μ : Profile n) (policy : CutPolicy n) (hp : policy.Legal μ) :
      ZeroTotalsAt kind Q E solver p μ policy ∧ ∀ (gap : ℕ → ℕ),
        (∀ m, 0 < m → ∀ ν : Profile m, Normalized ν → PaidAt (solver m) ν (gap m)) →
          ProgressAt p μ policy ((Finset.range (n + 1)).sup gap) := by
    cases hbranch : directChoice kind (positiveRoster μ) hn with
    | some i =>
      obtain ⟨hspec, hgap⟩ := direct_branch kind hn children hChildren μ policy Q E solver hbranch
      exact ⟨hspec, fun gap _ => hgap _⟩
    | none =>
      let m := (positiveRoster μ).card
      let owner := (positiveRoster μ).orderEmbOfFin rfl
      obtain ⟨ν, hnorm⟩ := normalized_roster μ
      obtain ⟨localPolicy, hlegal, hreply, hrun, hreach⟩ := hChild m () owner
        (fun i => (μ i).total) (evalHistory μ) μ ν policy (evalTranscript μ) hnorm.2 hp
      have hreplay (seed : Seed) (t : ℕ) :
          (childCall children μ).runFrom μ policy seed
            (.running (evalHistory μ) (evalTranscript μ) 0) t =
          liftState (fun i => (μ i).total) owner (evalHistory μ) (evalTranscript μ)
            ((solver m).run ν localPolicy seed t) := by
        change (children m ((), owner, fun i => (μ i).total, evalHistory μ)).runFrom
          μ policy seed (.running (evalHistory μ) (evalTranscript μ) 0) t = _
        simpa only [offset_zero, seedTail_zero] using hrun seed 0 t
      obtain ⟨hSpec, hProg⟩ := solver_branch kind hn children hChildren μ policy Q E solver hs
        hbranch ν localPolicy hnorm hlegal hreply hreplay (fun hl => hreach hl 0)
      refine ⟨hSpec, ?_⟩
      intro gap hgap seed t h tr d ht
      have hm : 0 < m := (solverCase kind hn μ hbranch).2.1
      have hle : gap m ≤ (Finset.range (n + 1)).sup gap :=
        Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le (roster_card_le μ)))
      obtain ⟨u, hu, hprogress⟩ := hProg (gap m) (hgap m hm ν hnorm.1) seed t h tr d ht
      exact ⟨u, hu.trans (Nat.succ_le_succ hle), hprogress⟩
  refine ⟨p, fun μ policy hp => (hProfile μ policy hp).1, ?_⟩
  intro gap hgap μ policy hp seed t h tr d ht _
  exact (hProfile μ policy hp).2 gap hgap seed t h tr d ht

theorem reduce_zero_totals (kind : Kind) (Q E : ℕ → ℝ)
    (solver : ∀ m : ℕ, Protocol m)
    (hs : ∀ m, 0 < m → WeightedSpec kind (equalWeights m) (Q m) (E m) (solver m)) :
    ∀ n, 0 < n → ∃ p : Protocol n, ZeroTotalsSpec kind Q E solver p := by
  intro n hn
  obtain ⟨p, hSpec, _⟩ := reduction kind Q E solver hs hn
  exact ⟨p, hSpec⟩

theorem reduce_zero_totals_paid (kind : Kind) (Q E : ℕ → ℝ)
    (solver : ∀ m : ℕ, Protocol m) (gap : ℕ → ℕ)
    (hs : ∀ m, 0 < m → WeightedSpec kind (equalWeights m) (Q m) (E m) (solver m))
    (hgap : ∀ m, 0 < m → ∀ ν : Profile m, Normalized ν → PaidAt (solver m) ν (gap m)) :
    ∀ n, 0 < n → ∃ p : Protocol n,
      ZeroTotalsSpec kind Q E solver p ∧ Fallback.PaidProgress p ((Finset.range (n + 1)).sup gap) := by
  intro n hn
  obtain ⟨p, hSpec, hProg⟩ := reduction kind Q E solver hs hn
  exact ⟨p, hSpec, hProg gap hgap⟩

private theorem survivor_le {n m : ℕ} (kind : Kind) (μ : Profile n)
    (h : survivorCount kind μ = some m) : m ≤ n := by
  cases kind with
  | cake =>
    change (if (positiveRoster μ).card = 0 then none else some _) = some m at h
    split at h
    · contradiction
    · exact (Option.some.inj h) ▸ roster_card_le μ
  | burntCake =>
    change (if (positiveRoster μ).card = n then some n else none) = some m at h
    split at h
    · exact (Option.some.inj h) ▸ le_rfl
    · contradiction

/-- Reduce to normalized solvers and charge the preprocessing in the global cap. -/
theorem zeroTotalsPrefixReady (kind : Kind) (Cq Ce : ℝ) (hCq : 0 ≤ Cq) (hCe : 0 ≤ Ce)
    (solver : ∀ m : ℕ, Protocol m) (gap : ℕ → ℕ)
    (hs : ∀ m, 0 < m →
      WeightedSpec kind (equalWeights m) (Cq * m) (Ce * m) (solver m))
    (hgap : ∀ m, 0 < m → ∀ profile : Profile m,
      Normalized profile → PaidAt (solver m) profile (gap m)) :
    let A := 1 + ⌈Cq⌉₊
    let B := max 1 ⌈Ce⌉₊
    ∀ n, 0 < n → ∃ p : Protocol n,
      let G := (Finset.range (n + 1)).sup gap
      ZeroTotalsSpec kind (fun m => Cq * m) (fun m => Ce * m) solver p ∧
      Fallback.PrefixReady p kind G (B * n) ∧
      ∀ (profile : Profile n) (policy : CutPolicy n), policy.Legal profile →
        (∫⁻ seed, (Fallback.prefixCost p profile policy G seed : ℝ≥0∞) ∂seedLaw) ≤
          (A * n : ℕ) := by
  dsimp only
  intro n hn
  let B := max 1 ⌈Ce⌉₊
  let G := (Finset.range (n + 1)).sup gap
  obtain ⟨p, hp, hProg⟩ := reduce_zero_totals_paid kind (fun m => Cq * m) (fun m => Ce * m)
    solver gap hs hgap n hn
  refine ⟨p, hp, Fallback.prefixReady_of_run
    (fun μ policy hl => (hp μ policy hl).1) ?_ hProg, ?_⟩
  · intro μ policy hl seed t h D q ht
    obtain ⟨_, hD, hProp, _, hBound⟩ := (hp μ policy hl).2.2.2.2.1 seed t h D q ht
    refine ⟨hD, hProp, ?_⟩
    cases he : survivorCount kind μ with
    | none =>
      rw [he] at hBound
      obtain ⟨_, i, _, rfl⟩ := hBound
      change 1 ≤ B*n
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
        (Nat.ne_zero_of_lt ((Nat.zero_lt_succ 0).trans_le (le_max_left _ _))) hn.ne')
    | some m =>
      rw [he] at hBound
      have hm : (m : ℝ) ≤ n := by exact_mod_cast survivor_le kind μ he
      have hCeB : Ce ≤ B := (Nat.le_ceil Ce).trans (by exact_mod_cast le_max_right 1 ⌈Ce⌉₊)
      have h : (D.1 : ℝ) ≤ (B : ℝ) * (n : ℝ) :=
        hBound.trans ((mul_le_mul_of_nonneg_left hm hCe).trans
          (mul_le_mul_of_nonneg_right hCeB (Nat.cast_nonneg n)))
      exact_mod_cast h
  · intro μ policy hl
    have hExpect := (hp μ policy hl).2.2.2.2.2
    have hTerm : (match survivorCount kind μ with
      | none => 0
      | some m => ENNReal.ofReal (Cq * ↑m)) ≤ ENNReal.ofReal (Cq * n) := by
      cases he : survivorCount kind μ with
      | none => exact zero_le
      | some m =>
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (by exact_mod_cast survivor_le kind μ he) hCq)
    have hCeil : Cq * (n : ℝ) ≤ (((⌈Cq⌉₊ * n) : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil Cq) (Nat.cast_nonneg n)
    have hQ := ENNReal.ofReal_le_ofReal hCeil
    rw [ENNReal.ofReal_natCast] at hQ
    calc
      _ ≤ p.expectedQueries μ policy := Fallback.prefixMean_le_expectedQueries p μ policy G
      _ ≤ (n : ℝ≥0∞) + ENNReal.ofReal (Cq * n) := hExpect.trans (add_le_add le_rfl hTerm)
      _ ≤ (n : ℝ≥0∞) + ((⌈Cq⌉₊ * n : ℕ) : ℝ≥0∞) := add_le_add le_rfl hQ
      _ = (((1 + ⌈Cq⌉₊) * n : ℕ) : ℝ≥0∞) := by
        rw [Nat.add_mul, one_mul, Nat.cast_add]


end ZeroTotals
end FairDivision.Cake
