import FairDivision.Cake.Protocol.IntervalProgram
import FairDivision.Cake.Protocol.FreshTape
import FairDivision.Cake.Protocol.Replay

/-! Replay finite families of measurable interval programs after a fixed random tape. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.MeasurableIntervalProgram

open FairDivision.Cake MeasureTheory
open scoped ENNReal

private def optionCode {α : Type} (a : Option α) : Unit ⊕ α := a.elim (.inl ()) Sum.inr

instance optionMeasurableSpace {α : Type} [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.comap optionCode inferInstance

theorem measurable_some {α : Type} [MeasurableSpace α] : Measurable (@some α) :=
  measurable_comap_iff.mpr measurable_inr

private theorem measurable_optionCode {α : Type} [MeasurableSpace α] :
    Measurable (@optionCode α) := comap_measurable _

theorem measurable_prod_option {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {f : A × Option B → C}
    (hNone : Measurable (fun a => f (a, none)))
    (hSome : Measurable (fun p : A × B => f (p.1, some p.2))) : Measurable f := by
  let g : A × (Unit ⊕ B) → C := fun p => f (p.1, p.2.elim (fun _ => none) some)
  have hg : Measurable g := Replay.measurable_prod_sum
    (hNone.comp measurable_fst) hSome
  have hf := hg.comp (measurable_fst.prodMk (measurable_optionCode.comp measurable_snd))
  convert hf using 1
  funext ⟨a, b⟩
  cases b <;> rfl

/-- Inputs encode the evaluation and cut replies at each public query index. -/
abbrev Reply := Option (ℝ ⊕ Point)
abbrev Input := ℕ → Reply
abbrev Signal (n : ℕ) (α : Type) := Query n ⊕ (ℕ × α)

/-- A pending query is issued when its reply has yet to arrive. The
second output gives the number of consumed replies on termination. -/
def parse {n : ℕ} {α : Type} :
    IntervalProgram n α → Input → ℕ → Signal n α
  | .done a, _, j => .inr (j, a)
  | .ask (.eval i l r _) k, input, j =>
      match input j with
      | some (.inl value) => parse (k value) input (j + 1)
      | _ => .inl (.inl (i, l, r))
  | .ask (.cut i l v) k, input, j =>
      match input j with
      | some (.inr mark) => parse (k (some mark)) input (j + 1)
      | _ => .inl (.inr (i, l, v))

private theorem parse_bind {n : ℕ} {α β : Type}
    (tree : IntervalProgram n α) (next : α → IntervalProgram n β) (input : Input) (j : ℕ) :
    parse (tree.bind next) input j = (parse tree input j).elim
      Sum.inl (fun p => parse (next p.2) input p.1) := by
  induction tree generalizing j with
  | done => rfl
  | ask q k ih =>
    cases q <;> simp only [IntervalProgram.bind, parse]
    all_goals
      cases h : input j with
      | none => rfl
      | some answer => cases answer <;> first | rfl | exact ih _ _

def Family {n : ℕ} {X α : Type} [MeasurableSpace X] [MeasurableSpace α]
    (tree : X → IntervalProgram n α) : Prop :=
  Measurable (fun p : X × Input × ℕ => parse (tree p.1) p.2.1 p.2.2)

theorem family_done {n : ℕ} {X α : Type} [MeasurableSpace X] [MeasurableSpace α]
    (f : X → α) (hf : Measurable f) : Family (n := n) (fun x => .done (f x)) :=
  measurable_inr.comp (measurable_snd.snd.prodMk (hf.comp measurable_fst))

theorem family_comp {n : ℕ} {X Y α : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace α] {f : X → IntervalProgram n α} {g : Y → X}
    (hf : Family f) (hg : Measurable g) : Family (fun y => f (g y)) :=
  hf.comp ((hg.comp measurable_fst).prodMk measurable_snd)

theorem family_ite {n : ℕ} {X α : Type} [MeasurableSpace X] [MeasurableSpace α]
    {cond : X → Prop} [DecidablePred cond] (hcond : MeasurableSet {x | cond x})
    {f g : X → IntervalProgram n α} (hf : Family f) (hg : Family g) :
    Family (fun x => if cond x then f x else g x) := by
  classical
  have hp : MeasurableSet {p : X × Input × ℕ | cond p.1} := hcond.preimage measurable_fst
  let hdec : DecidablePred (fun p : X × Input × ℕ => cond p.1) := fun p =>
    inferInstanceAs (Decidable (cond p.1))
  have hm := @Measurable.ite _ _ _ _ _ _ _ hdec hp hf hg
  unfold Family
  convert hm using 1
  funext x
  by_cases h : cond x.1 <;> simp [h]

theorem family_countable {n : ℕ} {X K α : Type} [MeasurableSpace X] [MeasurableSpace K]
    [MeasurableSpace α] [Countable K] [MeasurableSingletonClass K]
    {f : K → X → IntervalProgram n α} (hf : ∀ k, Family (f k))
    {key : X → K} (hkey : Measurable key) : Family (fun x => f (key x) x) := by
  have hm : Measurable (fun p : (X × Input × ℕ) × K => parse (f p.2 p.1.1) p.1.2.1 p.1.2.2) :=
    measurable_from_prod_countable_left hf
  exact hm.comp (measurable_id.prodMk (hkey.comp measurable_fst))

theorem family_prod_countable {n : ℕ} {X K α : Type} [MeasurableSpace X] [MeasurableSpace K]
    [MeasurableSpace α] [Countable K] [MeasurableSingletonClass K]
    {f : X × K → IntervalProgram n α} (hf : ∀ k, Family (fun x => f (x, k))) : Family f :=
  family_countable (fun k => family_comp (hf k) measurable_fst) measurable_snd

theorem family_option {n : ℕ} {X α β : Type} [MeasurableSpace X] [MeasurableSpace α]
    [MeasurableSpace β] {f : X × Option α → IntervalProgram n β}
    (hn : Family (fun x => f (x, none))) (hs : Family (fun p : X × α => f (p.1, some p.2))) :
    Family f := by
  have h : Measurable (fun p : (X × Input × ℕ) × Option α =>
      parse (f (p.1.1, p.2)) p.1.2.1 p.1.2.2) := by
    apply measurable_prod_option
    · exact hn
    · exact hs.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  exact h.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

@[fun_prop] theorem measurable_getD {α : Type} [MeasurableSpace α] :
    Measurable (fun p : α × Option α => p.2.getD p.1) :=
  measurable_prod_option measurable_id measurable_snd

theorem family_bind {n : ℕ} {X α β : Type}
    [MeasurableSpace X] [MeasurableSpace α] [MeasurableSpace β]
    {f : X → IntervalProgram n α} {g : X × α → IntervalProgram n β}
    (hf : Family f) (hg : Family g) : Family (fun x => (f x).bind fun r => g (x,r)) := by
  let dispatch : (X × Input) × Signal n α → Signal n β := fun p => p.2.elim
    Sum.inl (fun q => parse (g (p.1.1, q.2)) p.1.2 q.1)
  have hm : Measurable dispatch := by
    apply Replay.measurable_prod_sum
    · exact measurable_inl.comp measurable_snd
    · exact hg.comp ((measurable_fst.fst.prodMk measurable_snd.snd).prodMk
        (measurable_fst.snd.prodMk measurable_snd.fst))
  unfold Family
  have h := hm.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk hf)
  convert h using 1
  funext p
  exact parse_bind _ _ _ _

private theorem measurable_read : Measurable (fun p : Input × ℕ => p.1 p.2) :=
  measurable_from_prod_countable_left measurable_pi_apply

theorem family_eval {n : ℕ} :
    Family (fun p : Agent n × Point => IntervalProgram.evalPrefix p.1 p.2) := by
  let scan : ((Agent n × Point) × ℕ) × Reply → Signal n ℝ := fun p =>
    match p.2 with
    | some (.inl value) => .inr (p.1.2 + 1, value)
    | _ => .inl (.inl (p.1.1.1, 0, p.1.1.2))
  have hp : Measurable (fun p : (Agent n × Point) × ℕ => (p.1.1, (0 : Point), p.1.2)) :=
    measurable_fst.fst.prodMk (measurable_const.prodMk measurable_fst.snd)
  have hScan : Measurable scan := by
    apply measurable_prod_option
    · exact measurable_inl.comp (measurable_inl.comp hp)
    · apply Replay.measurable_prod_sum
      · exact measurable_inr.comp ((measurable_fst.snd.add_const 1).prodMk measurable_snd)
      · exact (measurable_inl.comp (measurable_inl.comp hp)).comp measurable_fst
  have H := hScan.comp ((measurable_fst.prodMk measurable_snd.snd).prodMk
    (measurable_read.comp measurable_snd))
  unfold Family
  convert H using 1
  funext p
  change parse (.ask (.eval p.1.1 0 p.1.2 p.1.2.2.1) (fun v : ℝ => .done v)) p.2.1 p.2.2 = _
  erw [parse.eq_2]
  cases h : p.2.1 p.2.2 with
  | none => simp [scan, Function.comp_def, h]
  | some a => cases a <;> simp [scan, Function.comp_def, h, parse]

theorem family_cut {n : ℕ} :
    Family (fun p : Agent n × ℝ => IntervalProgram.cutPrefix p.1 p.2) := by
  let scan : ((Agent n × ℝ) × ℕ) × Reply → Signal n (Option Point) := fun p =>
    match p.2 with
    | some (.inr mark) => .inr (p.1.2 + 1, some mark)
    | _ => .inl (.inr (p.1.1.1, 0, p.1.1.2))
  have hp : Measurable (fun p : (Agent n × ℝ) × ℕ => (p.1.1, (0 : Point), p.1.2)) :=
    measurable_fst.fst.prodMk (measurable_const.prodMk measurable_fst.snd)
  have hScan : Measurable scan := by
    apply measurable_prod_option
    · exact measurable_inl.comp (measurable_inr.comp hp)
    · apply Replay.measurable_prod_sum
      · exact (measurable_inl.comp (measurable_inr.comp hp)).comp measurable_fst
      · exact measurable_inr.comp ((measurable_fst.snd.add_const 1).prodMk
          (measurable_some.comp measurable_snd))
  have H := hScan.comp ((measurable_fst.prodMk measurable_snd.snd).prodMk
    (measurable_read.comp measurable_snd))
  unfold Family
  convert H using 1
  funext p
  change parse (.ask (.cut p.1.1 0 p.1.2) (fun x : Option Point => .done x)) p.2.1 p.2.2 = _
  erw [parse.eq_3]
  cases h : p.2.1 p.2.2 with
  | none => simp [scan, Function.comp_def, h]
  | some a => cases a <;> simp [scan, Function.comp_def, h, parse]


/-- Query a fixed finite list, updating a measurable array of answers. -/
theorem family_queryAgents {n : ℕ} {X α : Type} [MeasurableSpace X] [MeasurableSpace α]
    {query : X → Agent n → IntervalProgram n α} (hq : ∀ i, Family (fun x => query x i))
    (agents : List (Agent n)) {current : X → Agent n → α} (hc : Measurable current) :
    Family (fun x => IntervalProgram.queryAgents (query x) agents (current x)) := by
  classical
  have hUpdate (i : Agent n) : Measurable (fun p : (X × (Agent n → α)) × α =>
      Function.update p.1.2 i p.2) := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using (measurable_snd : Measurable (Prod.snd :
        (X × (Agent n → α)) × α → α))
    · rw [show (fun p : (X × (Agent n → α)) × α => Function.update p.1.2 i p.2 j) =
          (fun p => p.1.2 j) from funext fun p => Function.update_of_ne h _ _]
      exact (measurable_pi_apply j).comp measurable_fst.snd
  have step (agents : List (Agent n)) : Family (fun p : X × (Agent n → α) =>
      IntervalProgram.queryAgents (query p.1) agents p.2) := by
    induction agents with
    | nil => exact family_done _ measurable_snd
    | cons i rest ih =>
      exact family_bind (family_comp (hq i) measurable_fst)
        (family_comp ih (measurable_fst.fst.prodMk (hUpdate i)))
  exact family_comp (step agents) (measurable_id.prodMk hc)

/-- Vary the queried order with a measurable finite key such as a roster. -/
theorem family_queryAgents_by {n : ℕ} {X K α : Type} [MeasurableSpace X] [MeasurableSpace K]
    [MeasurableSpace α] [Countable K] [MeasurableSingletonClass K]
    {query : X → Agent n → IntervalProgram n α} (hq : ∀ i, Family (fun x => query x i))
    {key : X → K} (hk : Measurable key) (order : K → List (Agent n))
    {current : X → Agent n → α} (hc : Measurable current) :
    Family (fun x => IntervalProgram.queryAgents (query x) (order (key x)) (current x)) :=
  family_countable (fun k => family_queryAgents hq (order k) hc) hk

/-- Public histories put their most recent event first. Read a chronological position. -/
def eventAt {n : ℕ} (h : History n) (j : ℕ) : Option (Event n) :=
  if hj : j < h.1 then some (h.2 ⟨h.1 - (j + 1), by omega⟩) else none

private theorem measurable_on_history {n : ℕ} {A : Type} [MeasurableSpace A]
    {f : History n → A} (hf : ∀ k, Measurable (fun z : Fin k → Event n => f ⟨k, z⟩)) :
    Measurable f := by
  have h : Measurable (fun p : Unit × History n => f p.2) :=
    Replay.measurable_prod_sigma (fun k => (hf k).comp measurable_snd)
  exact h.comp ((measurable_const (a := ())).prodMk measurable_id)

private theorem measurable_size {n : ℕ} : Measurable (fun h : History n => h.1) :=
  measurable_on_history (fun _ => measurable_const)

private theorem measurable_eventAt {n : ℕ} (j : ℕ) : Measurable (fun h : History n => eventAt h j) := by
  apply measurable_on_history
  intro k
  by_cases h : j < k
  · let atIndex : Fin k := ⟨k - (j + 1), by omega⟩
    have hMeas : Measurable (fun z : Fin k → Event n => some (z atIndex)) :=
      measurable_some.comp (measurable_pi_apply atIndex)
    simpa only [eventAt, dite_eq_left h, atIndex] using hMeas
  · simp only [eventAt, dite_eq_right h]
    exact measurable_const

def readDraw {n : ℕ} : Option (Event n) → Point
  | some (.inr (.inr p)) => p
  | _ => 0

def readReply {n : ℕ} : Option (Event n) → Reply
  | some (.inl (_, r)) => some (.inl r)
  | some (.inr (.inl (_, r))) => some (.inr r)
  | _ => none

private theorem measurable_readDraw {n : ℕ} : Measurable (@readDraw n) := by
  have H : Measurable (fun p : Unit × Option (Event n) => readDraw p.2) := by
    apply measurable_prod_option
    · exact measurable_const
    · apply Replay.measurable_prod_sum
      · exact measurable_const
      · apply Replay.measurable_prod_sum
        · exact measurable_const
        · exact measurable_snd
  exact H.comp ((measurable_const (a := ())).prodMk measurable_id)

private theorem measurable_readReply {n : ℕ} : Measurable (@readReply n) := by
  have H : Measurable (fun p : Unit × Option (Event n) => readReply p.2) := by
    apply measurable_prod_option
    · exact measurable_const
    · apply Replay.measurable_prod_sum
      · exact measurable_some.comp (measurable_inl.comp measurable_snd.snd)
      · apply Replay.measurable_prod_sum
        · exact measurable_some.comp (measurable_inr.comp measurable_snd.snd)
        · exact measurable_const
  exact H.comp ((measurable_const (a := ())).prodMk measurable_id)

def tapeOf {n : ℕ} (draws : ℕ) (h : History n) : Fin draws → Point :=
  fun j => readDraw (eventAt h j.val)

def repliesOf {n : ℕ} (draws : ℕ) (h : History n) : Input :=
  fun j => readReply (eventAt h (draws + j))

def emit {n : ℕ} : Signal n (Division n) → Step n :=
  Sum.elim Sum.inl (fun p => .inr (.inr p.2))

def nextStep {n : ℕ} (draws : ℕ)
    (tree : (Fin draws → Point) → IntervalProgram n (Division n)) (h : History n) : Step n :=
  if h.1 < draws then .inr (.inl ()) else emit (parse (tree (tapeOf draws h)) (repliesOf draws h) 0)

/-- Stage the fixed finite tape, then replay only the physical queries. -/
def compile {n : ℕ} (draws : ℕ) (tree : (Fin draws → Point) → IntervalProgram n (Division n))
    (meas : Family tree) : Protocol n where
  next := nextStep draws tree
  measurable_next := by
    have hTape : Measurable (@tapeOf n draws) := Measurable.of_eval fun j =>
      measurable_readDraw.comp (measurable_eventAt j.val)
    have hReplies : Measurable (@repliesOf n draws) := Measurable.of_eval fun j =>
      measurable_readReply.comp (measurable_eventAt (draws + j))
    have hEmit : Measurable (@emit n) := measurable_inl.sumElim
      (measurable_inr.comp (measurable_inr.comp measurable_snd))
    have hPred : MeasurableSet {h : History n | h.1 < draws} :=
      measurable_size (MeasurableSet.of_discrete : MeasurableSet {j : ℕ | j < draws})
    exact Measurable.ite hPred measurable_const
      (hEmit.comp (meas.comp (hTape.prodMk (hReplies.prodMk measurable_const))))

/-- A query parser uses only the available replies at or after its cursor. -/
theorem parse_congr_after {n : ℕ} {α : Type} (tree : IntervalProgram n α)
    {u v : Input} (j : ℕ) (same : ∀ k ≥ j, u k = v k) : parse tree u j = parse tree v j := by
  induction tree generalizing j with
  | done => rfl
  | ask q k ih =>
    cases q <;> simp only [parse, same j le_rfl]
    all_goals
      cases v j with
      | none => rfl
      | some answer =>
        cases answer <;> first | rfl | exact ih _ _ (fun i hi => same i (by omega))

/-- Replace the recorded prefix and retain a supplied stream of future replies. -/
def prefixInput (previous : Input) (cursor : ℕ) (future : Input) : Input :=
  fun j => if j < cursor then previous j else future j

/-- The recorded prefix has reached the named continuation. -/
def AtContinuation {n : ℕ} {α : Type} (root current : IntervalProgram n α)
    (previous : Input) (cursor : ℕ) : Prop :=
  ∀ future, parse root (prefixInput previous cursor future) 0 = parse current future cursor

theorem atContinuation_zero {n : ℕ} {α : Type} (root : IntervalProgram n α) (u : Input) :
    AtContinuation root root u 0 := by
  intro future
  congr 2

private theorem prefixInput_step {old new : Input} {cursor : ℕ}
    (same : ∀ j < cursor, new j = old j) (future : Input) :
    prefixInput old cursor (prefixInput new (cursor + 1) future) =
      prefixInput new (cursor + 1) future := by
  funext j
  by_cases h : j < cursor
  · simp [prefixInput, h, same j h, Nat.lt_succ_of_lt h]
  · simp [prefixInput, h]

theorem AtContinuation.eval {n : ℕ} {α : Type} {root : IntervalProgram n α}
    {i : Agent n} {a b : Point} {ab : a ≤ b} {next : ℝ → IntervalProgram n α}
    {old new : Input} {cursor : ℕ} (reach : AtContinuation root (.ask (.eval i a b ab) next) old cursor)
    {value : ℝ} (hValue : new cursor = some (.inl value)) (same : ∀ j < cursor, new j = old j) :
    AtContinuation root (next value) new (cursor + 1) := by
  intro future
  have hp := reach (prefixInput new (cursor + 1) future)
  rw [prefixInput_step same] at hp
  refine hp.trans ?_
  erw [parse.eq_2]
  have h : prefixInput new (cursor + 1) future cursor = some (.inl value) := by
    simpa [prefixInput] using hValue
  rw [h]
  exact parse_congr_after _ _ (fun j hj => by simp [prefixInput, Nat.not_lt.mpr hj])

theorem AtContinuation.cut {n : ℕ} {α : Type} {root : IntervalProgram n α}
    {i : Agent n} {a : Point} {amount : ℝ} {next : Option Point → IntervalProgram n α}
    {old new : Input} {cursor : ℕ} (reach : AtContinuation root (.ask (.cut i a amount) next) old cursor)
    {mark : Point} (hMark : new cursor = some (.inr mark)) (same : ∀ j < cursor, new j = old j) :
    AtContinuation root (next (some mark)) new (cursor + 1) := by
  intro future
  have hp := reach (prefixInput new (cursor + 1) future)
  rw [prefixInput_step same] at hp
  refine hp.trans ?_
  erw [parse.eq_3]
  have h : prefixInput new (cursor + 1) future cursor = some (.inr mark) := by
    simpa [prefixInput] using hMark
  rw [h]
  exact parse_congr_after _ _ (fun j hj => by simp [prefixInput, Nat.not_lt.mpr hj])

end FairDivision.Cake.MeasurableIntervalProgram
