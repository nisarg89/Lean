import FairDivision.Cake.Algorithms.EvenPazInterval

/-! # A single observed-only Even–Paz stage -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Fallback.Stage

open MeasureTheory Set

abbrev Output (n : ℕ) := Finset (Agent n) × Finset (Agent n) × Point × (Interval × Interval)

/-- The first history is the immutable stage entry; the second is the live visible history. -/
abbrev Frame (n : ℕ) := History n × History n × QueryHistory n

def FrameSpec {n : ℕ} (m paid : ℕ) (start final : Frame n) : Prop :=
  final.1 = start.1 ∧ final.2.1.1 = start.2.1.1 + paid ∧
    final.2.2.1 = start.2.2.1 + paid ∧ m ≤ paid ∧ paid ≤ 2 * m

/-- Refinement of the rank and ownership contracts at a single recursion node. -/
def SplitSpec {n : ℕ} (kind : Kind) (profile : Profile n) (roster : Finset (Agent n))
    (I : Interval) (out : Output n) : Prop :=
  let (left, right, x, L, R) := out
  let m := roster.card
  let k := m / 2
  Disjoint left right ∧ left ∪ right = roster ∧ left.card = k ∧ right.card = m - k ∧
    x ∈ Icc I.1 I.2.1 ∧ (L, R) = splitInterval I x ∧
    Disjoint L.points R.points ∧ L.points ∪ R.points = I.points ∧
    x ∉ L.points ∧ (x ∈ R.points ↔ x ∈ I.points) ∧
    (∀ i ∈ left, Meets kind ((k : ℝ) / m * (profile i).measure.real I.points)
      ((profile i).measure.real L.points)) ∧
    ∀ i ∈ right, Meets kind (((m - k : ℕ) : ℝ) / m * (profile i).measure.real I.points)
      ((profile i).measure.real R.points)


abbrev Marks (n : ℕ) := Agent n → Point
private abbrev Candidate (n : ℕ) := Finset (Agent n) × Agent n
abbrev Result (n : ℕ) := Unit ⊕ Output n

private def Good {n : ℕ} (kind : Kind) (roster : Finset (Agent n))
    (marks : Marks n) (c : Candidate n) : Prop :=
  (c.1 ⊆ roster ∧ c.1.card = roster.card / 2 ∧ c.2 ∈ c.1) ∧
  (∀ i ∈ c.1, match kind with
    | .cake => marks i ≤ marks c.2
    | .burntCake => marks c.2 ≤ marks i) ∧
  ∀ i ∈ roster \ c.1, match kind with
    | .cake => marks c.2 ≤ marks i
    | .burntCake => marks i ≤ marks c.2

private theorem good_exists {n : ℕ} (kind : Kind) (roster : Finset (Agent n))
    (hm : 2 ≤ roster.card) (marks : Marks n) : ∃ c, Good kind roster marks c := by
  obtain ⟨l, r, x, hd, hu, hl, _, ⟨i, hi, rfl⟩, h₁, h₂⟩ := rankedSplit_exists kind roster marks hm
  have hs : l ⊆ roster := hu ▸ Finset.subset_union_left
  have hr : roster \ l = r := by
    ext j
    rw [← hu, Finset.mem_sdiff, Finset.mem_union]
    have hdis : j ∈ l → j ∈ r → False := fun hjl hjr ↦ Finset.disjoint_left.mp hd hjl hjr
    tauto
  refine ⟨(l, i), ⟨hs, hl, hi⟩, h₁, ?_⟩
  change ∀ j ∈ roster \ l, _
  exact hr.symm ▸ h₂

private theorem measurableSet_good {n : ℕ} (kind : Kind) (roster : Finset (Agent n))
    (c : Candidate n) : MeasurableSet {marks : Marks n | Good kind roster marks c} := by
  have hb (s : Finset (Agent n)) (p : Agent n → Marks n → Prop)
      (hp : ∀ i, MeasurableSet {marks | p i marks}) :
      MeasurableSet {marks | ∀ i ∈ s, p i marks} := by
    have he : {marks | ∀ i ∈ s, p i marks} = ⋂ i, ⋂ (_ : i ∈ s), {marks | p i marks} := by
      ext marks
      simp
    rw [he]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ : i ∈ s ↦ hp i
  apply (MeasurableSet.const _).inter
  apply MeasurableSet.inter <;> apply hb <;> intro i <;> cases kind
  · exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply c.2)
  · exact measurableSet_le (measurable_pi_apply c.2) (measurable_pi_apply i)
  · exact measurableSet_le (measurable_pi_apply c.2) (measurable_pi_apply i)
  · exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply c.2)

private def render {n : ℕ} (roster : Finset (Agent n)) (I : Interval)
    (c : Candidate n) (marks : Marks n) : Output n :=
  (c.1, roster \ c.1, marks c.2, splitInterval I (marks c.2))

private def scan {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval) :
    List (Candidate n) → Marks n → Result n
  | [], _ => .inl ()
  | c :: cs, marks => by
    classical
    exact if Good kind roster marks c then .inr (render roster I c marks) else scan kind roster I cs marks

private theorem scan_spec {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval)
    (marks : Marks n) (cs : List (Candidate n)) (h : ∃ c ∈ cs, Good kind roster marks c) :
    ∃ c, scan kind roster I cs marks = .inr (render roster I c marks) ∧ Good kind roster marks c := by
  classical
  induction cs with
  | nil => simp at h
  | cons c cs ih =>
    by_cases hc : Good kind roster marks c
    · exact ⟨c, by simp [scan, hc], hc⟩
    · obtain ⟨d, hd, hg⟩ := h
      have hd' : d ∈ cs := (List.mem_cons.mp hd).resolve_left (fun he ↦ hc (he ▸ hg))
      obtain ⟨d', he, hg'⟩ := ih ⟨d, hd', hg⟩
      exact ⟨d', by simpa [scan, hc] using he, hg'⟩

private theorem measurable_split {n : ℕ} (I : Interval) (i : Agent n) :
    Measurable (fun marks : Marks n ↦ splitInterval I (marks i)) := by
  have hm : Measurable (fun marks : Marks n ↦ marks i) := measurable_pi_apply i
  have hf : Measurable (fun marks : Marks n ↦ if marks i = I.1 then I.2.2.1 else true) :=
    Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const measurable_const
  exact (measurable_const.prodMk (hm.prodMk measurable_const)).prodMk
    (hm.prodMk (measurable_const.prodMk (hf.prodMk measurable_const)))

private theorem measurable_scan {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval)
    (cs : List (Candidate n)) : Measurable (scan kind roster I cs) := by
  classical
  induction cs with
  | nil => exact measurable_const
  | cons c cs ih =>
    exact Measurable.ite (measurableSet_good kind roster c) (measurable_inr.comp
      (measurable_const.prodMk (measurable_const.prodMk
        ((measurable_pi_apply c.2).prodMk (measurable_split I c.2))))) ih

private def candidates {n : ℕ} (roster : Finset (Agent n)) : List (Candidate n) :=
  (roster.powerset ×ˢ roster).toList

/-- A fixed finite candidate order resolves ties; no values are requested here. -/
def finish {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval)
    (marks : Marks n) : Result n :=
  scan kind roster I (candidates roster) marks

theorem measurable_finish {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval) :
    Measurable (finish kind roster I) := measurable_scan kind roster I _

abbrev Ready (n : ℕ) := Finset (Agent n) × Marks n
abbrev State (n : ℕ) := Ready n ⊕ (Ready n × ℝ)
abbrev Command (n : ℕ) := Query n ⊕ Result n
abbrev Machine (n : ℕ) := State n × Frame n

def State.ready {n : ℕ} : State n → Ready n := Sum.elim id Prod.fst

private def evalReq {n : ℕ} (I : Interval) (i : Agent n) : EvalQuery n := (i, I.1, I.2.1)

private def cutReq {n : ℕ} (m : ℕ) (I : Interval) (i : Agent n) (mass : ℝ) : CutQuery n :=
  (i, I.1, ((m / 2 : ℕ) : ℝ) / m * mass)

private def readyCommand {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval)
    (s : Ready n) : Command n :=
  if h : s.1.Nonempty then .inl (.inl (evalReq I (s.1.min' h)))
  else .inr (finish kind roster I s.2)

private def pendingCommand {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval)
    (s : Finset (Agent n) × (Marks n × ℝ)) : Command n :=
  if h : s.1.Nonempty then .inl (.inr (cutReq roster.card I (s.1.min' h) s.2.2))
  else .inr (finish kind roster I s.2.1)

/-- The two command phases read only the remaining roster, observed marks and observed mass. -/
def command {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval) :
    State n → Command n :=
  Sum.elim (readyCommand kind roster I)
    (fun s ↦ pendingCommand kind roster I (s.1.1, s.1.2, s.2))

theorem measurable_command {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval) :
    Measurable (command kind roster I) := by
  have hr : Measurable (readyCommand kind roster I) := by
    apply measurable_from_prod_countable_right
    intro r
    by_cases h : r.Nonempty
    · simp only [readyCommand, dite_eq_left h]
      exact (measurable_const : Measurable (fun _ : Marks n ↦
        (Sum.inl (Sum.inl (evalReq I (r.min' h))) : Command n)))
    · simp only [readyCommand, dite_eq_right h]
      exact measurable_inr.comp (measurable_finish kind roster I)
  have hp : Measurable (pendingCommand kind roster I) := by
    apply measurable_from_prod_countable_right
    intro r
    by_cases h : r.Nonempty
    · have hc : Measurable (fun p : Marks n × ℝ ↦ cutReq roster.card I (r.min' h) p.2) :=
        measurable_const.prodMk (measurable_const.prodMk (measurable_const.mul measurable_snd))
      simp only [pendingCommand, dite_eq_left h]
      exact measurable_inl.comp (measurable_inr.comp hc)
    · simp only [pendingCommand, dite_eq_right h]
      exact measurable_inr.comp ((measurable_finish kind roster I).comp measurable_fst)
  exact hr.sumElim (hp.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk measurable_snd)))

private def store {n : ℕ} (i : Agent n) (s : Ready n) (y : Point) : Ready n :=
  (s.1.erase i, Function.update s.2 i y)

def receiveEval {n : ℕ} (I : Interval) (i : Agent n) (s : Ready n × ℝ) : State n :=
  if s.2 = 0 then .inl (store i s.1 I.1) else .inr s

def receiveCut {n : ℕ} (i : Agent n) (s : Ready n × Point) : State n := .inl (store i s.1 s.2)

private theorem measurable_store {n : ℕ} (i : Agent n) :
    Measurable (fun s : Ready n × Point ↦ store i s.1 s.2) := by
  apply ((measurable_of_countable (fun r : Finset (Agent n) ↦ r.erase i)).comp
    measurable_fst.fst).prodMk
  refine Measurable.of_eval fun j ↦ ?_
  by_cases h : j = i
  · subst j
    simpa [store] using (measurable_snd : Measurable (Prod.snd : Ready n × Point → Point))
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst.snd

theorem measurable_receiveEval {n : ℕ} (I : Interval) (i : Agent n) :
    Measurable (receiveEval I i) :=
  Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (measurable_inl.comp ((measurable_store i).comp (measurable_fst.prodMk measurable_const)))
    measurable_inr

theorem measurable_receiveCut {n : ℕ} (i : Agent n) : Measurable (receiveCut i) :=
  measurable_inl.comp (measurable_store i)

private def evalFrame {n : ℕ} (f : Frame n) (q : EvalQuery n) (y : ℝ) : Frame n :=
  (f.1, f.2.1.push (.inl (q, y)), f.2.2.push (.inl (q, y)))

private def cutFrame {n : ℕ} (f : Frame n) (q : CutQuery n) (y : Point) : Frame n :=
  (f.1, f.2.1.push (.inr (.inl (q, y))), f.2.2.push (.inr (q, y)))

/-- Execute one issued command against the model; terminal states absorb without queries. -/
def advance {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval)
    (profile : Profile n) (policy : CutPolicy n) (s : Machine n) : Machine n :=
  match command kind roster I s.1 with
  | .inl (.inl q) =>
      let y := (profile q.1).eval q.2.1 q.2.2
      (receiveEval I q.1 (s.1.ready, y), evalFrame s.2 q y)
  | .inl (.inr q) =>
      let y := policy.reply (s.2.2.2, q)
      (receiveCut q.1 (s.1.ready, y), cutFrame s.2 q y)
  | .inr _ => s

def LegalQuery {n : ℕ} (profile : Profile n) : Query n → Prop
  | .inl q => q.2.1 ≤ q.2.2
  | .inr q => q.Feasible profile

/-- Only legal issued queries extend the trace; there are no free actions or private draws. -/
inductive Trace {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval)
    (profile : Profile n) (policy : CutPolicy n) : ℕ → Machine n → Machine n → Prop
  | nil (s : Machine n) : Trace kind roster I profile policy 0 s s
  | step {s t : Machine n} {p : ℕ} {q : Query n}
      (hcmd : command kind roster I s.1 = .inl q) (hlegal : LegalQuery profile q)
      (tail : Trace kind roster I profile policy p (advance kind roster I profile policy s) t) :
      Trace kind roster I profile policy (p + 1) s t

theorem Trace.frame {n : ℕ} {kind : Kind} {roster : Finset (Agent n)} {I : Interval}
    {profile : Profile n} {policy : CutPolicy n} {paid : ℕ} {s t : Machine n}
    (h : Trace kind roster I profile policy paid s t) :
    t.2.1 = s.2.1 ∧ t.2.2.1.1 = s.2.2.1.1 + paid ∧ t.2.2.2.1 = s.2.2.2.1 + paid := by
  induction h with
  | nil => simp
  | @step s t p q hcmd _ _ ih =>
    cases q <;> simp [advance, hcmd, evalFrame, cutFrame, History.push, QueryHistory.push] at ih <;>
      exact ⟨ih.1, by omega, by omega⟩

theorem Trace.iterate {n : ℕ} {kind : Kind} {roster : Finset (Agent n)} {I : Interval}
    {profile : Profile n} {policy : CutPolicy n} {paid : ℕ} {s t : Machine n}
    (h : Trace kind roster I profile policy paid s t) :
    (advance kind roster I profile policy)^[paid] s = t := by
  induction h with
  | nil => rfl
  | step _ _ _ ih => rw [Function.iterate_succ_apply, ih]

private def Marked {n : ℕ} (profile : Profile n) (roster : Finset (Agent n)) (I : Interval)
    (s : Ready n) : Prop :=
  ∀ i ∈ roster, i ∉ s.1 → IsFallbackMark profile i I.1 I.2.1 roster.card (roster.card / 2) (s.2 i)

private theorem marked_store {n : ℕ} (profile : Profile n) (roster : Finset (Agent n)) (I : Interval)
    (s : Ready n) (i : Agent n) (y : Point) (hm : Marked profile roster I s)
    (hy : IsFallbackMark profile i I.1 I.2.1 roster.card (roster.card / 2) y) :
    Marked profile roster I (store i s y) := by
  intro j hj hnot
  by_cases hji : j = i
  · subst j
    simpa [store] using hy
  · have hnr : j ∉ s.1 := fun h ↦ hnot (Finset.mem_erase.mpr ⟨hji, h⟩)
    simpa [store, Function.update_of_ne hji] using hm j hj hnr

private theorem collect {n : ℕ} (kind : Kind) (profile : Profile n) (policy : CutPolicy n)
    (hlegal : policy.Legal profile) (roster : Finset (Agent n)) (I : Interval)
    (hab : I.1 ≤ I.2.1) (hm : 2 ≤ roster.card) :
    ∀ p (r : Finset (Agent n)) (marks : Marks n) (f : Frame n),
      r.card = p → r ⊆ roster → Marked profile roster I (r, marks) →
      ∃ paid marks' f', Trace kind roster I profile policy paid (.inl (r, marks), f)
          (.inl (∅, marks'), f') ∧
        p ≤ paid ∧ paid ≤ 2 * p ∧ Marked profile roster I (∅, marks') := by
  intro p
  induction p with
  | zero =>
    intro r marks f hr _ hmark
    have he := Finset.card_eq_zero.mp hr
    subst r
    exact ⟨0, marks, f, .nil _, by omega, by omega, hmark⟩
  | succ p ih =>
    intro r marks f hr hs hmark
    have hne : r.Nonempty := Finset.card_pos.mp (by omega)
    let i := r.min' hne
    have hi : i ∈ r := Finset.min'_mem _ _
    have hp : (r.erase i).card = p := by rw [Finset.card_erase_of_mem hi, hr]; omega
    have hs' : r.erase i ⊆ roster := (Finset.erase_subset _ _).trans hs
    let q := evalReq I i
    let mass := (profile i).eval I.1 I.2.1
    let fe := evalFrame f q mass
    have he : command kind roster I (.inl (r, marks)) = .inl (.inl q) := by
      simp [command, readyCommand, hne, q, i]
    have hel : LegalQuery profile (.inl q) := hab
    by_cases hz : mass = 0
    · have hzmark : IsFallbackMark profile i I.1 I.2.1 roster.card (roster.card / 2) I.1 := by
        simp [IsFallbackMark, mass, hz]
      obtain ⟨paid, marks', f', ht, hl, hu, hmarked⟩ :=
        ih (r.erase i) (Function.update marks i I.1) fe hp hs'
          (marked_store profile roster I (r, marks) i I.1 hmark hzmark)
      refine ⟨paid + 1, marks', f', ?_, by omega, by omega, hmarked⟩
      apply Trace.step he hel
      rw [advance, he]
      change Trace kind roster I profile policy paid (receiveEval I i ((r, marks), mass), fe) _
      rw [receiveEval, ite_eq_left hz]
      exact ht
    · have hk : 0 < roster.card / 2 := by omega
      have hkm : roster.card / 2 < roster.card := by omega
      have hpos : 0 < mass := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
      let qc := cutReq roster.card I i mass
      let y := policy.reply (fe.2.2, qc)
      have hf : qc.Feasible profile :=
        (markQuery_interior profile i I.1 I.2.1 hk hkm hpos).1
      have hmarky : IsFallbackMark profile i I.1 I.2.1 roster.card (roster.card / 2) y := by
        have hy := hlegal fe.2.2 qc hf
        change (if mass = 0 then y = I.1 else qc.Answers profile y)
        rw [ite_eq_right hz]
        exact hy
      have hc : command kind roster I (.inr ((r, marks), mass)) = .inl (.inr qc) := by
        simp [command, pendingCommand, hne, qc, i]
      obtain ⟨paid, marks', f', ht, hl, hu, hmarked⟩ :=
        ih (r.erase i) (Function.update marks i y) (cutFrame fe qc y) hp hs'
          (marked_store profile roster I (r, marks) i y hmark hmarky)
      refine ⟨paid + 1 + 1, marks', f', ?_, by omega, by omega, hmarked⟩
      apply Trace.step he hel
      have hav : advance kind roster I profile policy (.inl (r, marks), f) =
          (.inr ((r, marks), mass), fe) := by
        rw [advance, he]
        exact congrArg (fun a => (a, fe)) (ite_eq_right hz)
      rw [hav]
      have hcl : LegalQuery profile (.inr qc) := hf
      apply Trace.step hc hcl
      rw [advance, hc]
      exact ht


theorem finish_spec {n : ℕ} (kind : Kind) (profile : Profile n) (roster : Finset (Agent n))
    (I : Interval) (hab : I.1 ≤ I.2.1) (hm : 2 ≤ roster.card) (marks : Marks n)
    (hmark : ∀ i ∈ roster, IsFallbackMark profile i I.1 I.2.1 roster.card (roster.card / 2) (marks i)) :
    ∃ out, finish kind roster I marks = .inr out ∧ SplitSpec kind profile roster I out := by
  have hk : 0 < roster.card / 2 := by omega
  have hkm : roster.card / 2 < roster.card := by omega
  obtain ⟨d, hd⟩ := good_exists kind roster hm marks
  have hmem : d ∈ candidates roster := by
    simp only [candidates, Finset.mem_toList, Finset.mem_product, Finset.mem_powerset]
    exact ⟨hd.1.1, hd.1.1 hd.1.2.2⟩
  obtain ⟨c, hscan, ⟨hs, hcard, hc⟩, hl, hr⟩ :=
    scan_spec kind roster I marks (candidates roster) ⟨d, hmem, hd⟩
  let x := marks c.2
  have hrank : RankedSplit kind marks c.1 (roster \ c.1) x := ⟨⟨c.2, hc, rfl⟩, hl, hr⟩
  have hx : x ∈ Icc I.1 I.2.1 := by
    have h := hmark c.2 (hs hc)
    unfold IsFallbackMark at h
    split at h
    · change marks c.2 ∈ Icc I.1 I.2.1
      rw [h]
      exact left_mem_Icc.mpr hab
    · rename_i hne
      have hpos : 0 < (profile c.2).eval I.1 I.2.1 :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      exact Ioo_subset_Icc_self ((markQuery_interior profile c.2 I.1 I.2.1 hk hkm hpos).2 _ h)
  have hmass := rankedSplit_masses kind profile I c.1 (roster \ c.1) marks x hab hk hkm
    (fun i hi ↦ hmark i (hi.elim (fun h ↦ hs h) (fun h ↦ (Finset.mem_sdiff.mp h).1))) hrank
  obtain ⟨hdisj, hpartition, hnot, hown⟩ := splitInterval_spec I x hx
  refine ⟨render roster I c marks, hscan, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs,
    hcard, (Finset.card_sdiff_of_subset hs).trans (by rw [hcard]), hx, rfl,
    hdisj, hpartition, hnot, hown, hmass⟩

def initial {n : ℕ} (roster : Finset (Agent n)) (I : Interval) (f : Frame n) : Machine n :=
  (.inl (roster, fun _ ↦ I.1), f)

/-- The mathematical driver is bounded; surplus ticks at a terminal state are inert. -/
def run {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval)
    (profile : Profile n) (policy : CutPolicy n) (f : Frame n) : Machine n :=
  (advance kind roster I profile policy)^[2 * roster.card] (initial roster I f)

/-- From any frozen/live frame, the bounded machine finishes with a legal trace and
returns the owned split, having queried each agent once or twice. -/
theorem stage_spec {n : ℕ} (kind : Kind) (profile : Profile n) (policy : CutPolicy n)
    (hlegal : policy.Legal profile) (roster : Finset (Agent n)) (I : Interval)
    (hab : I.1 ≤ I.2.1) (hm : 2 ≤ roster.card) (f : Frame n) :
    ∃ paid final out,
      Trace kind roster I profile policy paid (initial roster I f) final ∧
      run kind roster I profile policy f = final ∧
      command kind roster I final.1 = .inr (.inr out) ∧
      FrameSpec roster.card paid f final.2 ∧ SplitSpec kind profile roster I out := by
  have hstart : Marked profile roster I (roster, fun _ ↦ I.1) := fun _ hi hn ↦ (hn hi).elim
  obtain ⟨paid, marks, f', ht, hlow, hhigh, hmarks⟩ :=
    collect kind profile policy hlegal roster I hab hm roster.card roster _ f rfl
      (Finset.Subset.refl _) hstart
  obtain ⟨out, hout, hspec⟩ := finish_spec kind profile roster I hab hm marks
    (fun i hi ↦ hmarks i hi (Finset.notMem_empty i))
  let final : Machine n := (.inl (∅, marks), f')
  have hcmd : command kind roster I final.1 = .inr (.inr out) := by
    change readyCommand kind roster I (∅, marks) = _
    simp [readyCommand, hout]
  let next := advance kind roster I profile policy
  have hnext : next final = final := by simp [next, advance, hcmd]
  have hstay (j : ℕ) : next^[j] final = final := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply, hnext, ih]
  have hrun : run kind roster I profile policy f = final := by
    change next^[2 * roster.card] (initial roster I f) = final
    have hiter : next^[paid] (initial roster I f) = final := ht.iterate
    rw [show 2 * roster.card = 2 * roster.card - paid + paid by omega,
      Function.iterate_add_apply, hiter, hstay]
  obtain ⟨hf, hh, hq⟩ := ht.frame
  exact ⟨paid, final, out, ht, hrun, hcmd, ⟨hf, hh, hq, hlow, hhigh⟩, hspec⟩


private theorem measurable_split_joint {n : ℕ} (i : Agent n) :
    Measurable (fun p : Interval × Marks n ↦ splitInterval p.1 (p.2 i)) := by
  have hm : Measurable (fun p : Interval × Marks n ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have ha : Measurable (fun p : Interval × Marks n ↦ p.1.1) := measurable_fst.fst
  have hl : Measurable (fun p : Interval × Marks n ↦ p.1.2.2.1) := measurable_fst.snd.snd.fst
  have hf : Measurable (fun p : Interval × Marks n ↦ if p.2 i = p.1.1 then p.1.2.2.1 else true) :=
    Measurable.ite (measurableSet_eq_fun hm ha) hl measurable_const
  exact (ha.prodMk (hm.prodMk (hl.prodMk measurable_const))).prodMk
    (hm.prodMk (measurable_fst.snd.fst.prodMk (hf.prodMk measurable_fst.snd.snd.snd)))

private theorem measurable_finish_joint {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) :
    Measurable (fun p : Interval × Marks n ↦ finish kind roster p.1 p.2) := by
  classical
  change Measurable (fun p : Interval × Marks n ↦ scan kind roster p.1 (candidates roster) p.2)
  generalize candidates roster = cs
  induction cs with
  | nil => exact measurable_const
  | cons c cs ih =>
    exact Measurable.ite ((measurableSet_good kind roster c).preimage measurable_snd)
      (measurable_inr.comp (measurable_const.prodMk (measurable_const.prodMk
        (((measurable_pi_apply c.2).comp measurable_snd).prodMk (measurable_split_joint c.2))))) ih

/-- Measurability is joint in the current roster, owned span, and collected observations. -/
theorem measurable_command_joint {n : ℕ} (kind : Kind) :
    Measurable (fun p : Finset (Agent n) × Interval × State n ↦ command kind p.1 p.2.1 p.2.2) := by
  apply measurable_from_prod_countable_right
  intro roster
  have hReady : Measurable (fun p : Finset (Agent n) × Interval × Marks n ↦
      readyCommand kind roster p.2.1 (p.1, p.2.2)) := by
    apply measurable_from_prod_countable_right
    intro r
    by_cases h : r.Nonempty
    · simp only [readyCommand, dite_eq_left h]
      have he : Measurable (fun p : Interval × Marks n ↦ evalReq p.1 (r.min' h)) :=
        measurable_const.prodMk (measurable_fst.fst.prodMk measurable_fst.snd.fst)
      exact measurable_inl.comp (measurable_inl.comp he)
    · simp only [readyCommand, dite_eq_right h]
      exact measurable_inr.comp (measurable_finish_joint kind roster)
  have hPending : Measurable (fun p : Finset (Agent n) × Interval × (Marks n × ℝ) ↦
      pendingCommand kind roster p.2.1 (p.1, p.2.2)) := by
    apply measurable_from_prod_countable_right
    intro r
    by_cases h : r.Nonempty
    · simp only [pendingCommand, dite_eq_left h]
      have hc : Measurable (fun p : Interval × (Marks n × ℝ) ↦
          cutReq roster.card p.1 (r.min' h) p.2.2) :=
        measurable_const.prodMk (measurable_fst.fst.prodMk (measurable_const.mul measurable_snd.snd))
      exact measurable_inl.comp (measurable_inr.comp hc)
    · simp only [pendingCommand, dite_eq_right h]
      exact measurable_inr.comp ((measurable_finish_joint kind roster).comp
        (measurable_fst.prodMk measurable_snd.fst))
  let e := MeasurableEquiv.prodSumDistrib Interval (Ready n) (Ready n × ℝ)
  have hf := ((hReady.comp (measurable_snd.fst.prodMk
    (measurable_fst.prodMk measurable_snd.snd))).sumElim
    (hPending.comp (measurable_snd.fst.fst.prodMk
      (measurable_fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd))))).comp e.measurable
  convert hf using 1
  funext p
  rcases p with ⟨I, s⟩
  cases s <;> rfl

/-- The zero-mass transition needs only the observed Eval answer and current span. -/
theorem measurable_receiveEval_joint {n : ℕ} :
    Measurable (fun p : Agent n × Interval × (Ready n × ℝ) ↦ receiveEval p.2.1 p.1 p.2.2) := by
  apply measurable_from_prod_countable_right
  intro i
  exact Measurable.ite (measurableSet_eq_fun measurable_snd.snd measurable_const)
    (measurable_inl.comp ((measurable_store i).comp
      (measurable_snd.fst.prodMk measurable_fst.fst))) (measurable_inr.comp measurable_snd)

theorem measurable_receiveCut_joint {n : ℕ} :
    Measurable (fun p : Agent n × (Ready n × Point) ↦ receiveCut p.1 p.2) :=
  measurable_from_prod_countable_right measurable_receiveCut

end FairDivision.Cake.Fallback.Stage
