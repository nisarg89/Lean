import BalancedFairDivision.Addendum.CakeRWUniformEvalFirst
import BalancedFairDivision.Addendum.CakeRWUniformProtocol

/-!
# Full uniform protocol: eval phase, then the cut phase

`fullProtocol Φ agent` asks the grid evals `[0, k/cells]` for `k = 0, …, cells`, reads the
transcript into a grid vector, applies the uniform datum `Φ`, and runs the cut phase of the
resulting plan. For a valid oracle on an identical profile, the read vector is the common
grid vector, so the output is the one given by the uniform wiring theorem. The cut phase
is reused from that theorem through the oracle shifted past the eval transcript.
-/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.CakeRWUniformFull

open Set FairDivision.BF.Addendum CakeQueryModel CakeGridQueryAssembly CakeGridInterpolation
open FairDivision.BF.Addendum.CakeQueryUpper
open BalancedFairDivision.Addendum.CakeRWUniformPlan
open BalancedFairDivision.Addendum.CakeRWUniformEvalFirst
open BalancedFairDivision.Addendum.CakeRWUniformProtocol
open BalancedFairDivision.Addendum.CakeGridPlanExistence

/-- The reply recorded by the `k`-th query of a transcript, counted from the first query. -/
noncomputable def evalReplyAt {Agent : Type*} (history : History Agent) (k : ℕ) : ℝ :=
  match history.reverse[k]? with
  | some ⟨.eval _ _ _ _, x⟩ => x
  | _ => 0

/-- The grid vector read from the first `cells + 1` eval queries of a transcript. -/
noncomputable def readVec {Agent : Type*} (cells : ℕ) (history : History Agent) :
    Fin (cells + 1) → ℝ :=
  fun k => evalReplyAt history k.val

/-- The output: a number of slots and the replaced cut points. -/
abbrev CakeOutput := Σ slots : ℕ, Fin (slots + 1) → Point

/-- Eval the grid for `cells + 1` steps, then apply `Φ` to the read vector and run the cut
phase of its plan. -/
noncomputable def fullProtocol {n cells : ℕ}
    (Φ : (Fin (cells + 1) → ℝ) → GridData n cells) {Agent : Type*} (agent : Agent) :
    Protocol Agent CakeOutput := fun history =>
  if h : history.length ≤ cells then
    .inl (gridEval agent cells history.length h)
  else
    match (Φ (readVec cells history)).plan.schedule[history.length - (cells + 1)]? with
    | some target => .inl (.cut agent cakeStart target)
    | none => .inr ⟨(Φ (readVec cells history)).slots,
        (Φ (readVec cells history)).plan.replace (fun target => recordedCut target history)⟩

/-- Re-tag a cut-phase outcome as a full-protocol outcome, after the eval transcript `E`. -/
def liftOutcome {Agent : Type*} {n cells : ℕ} (E : History Agent) (D : GridData n cells) :
    Sum (History Agent) (Fin (D.slots + 1) → Point) → Sum (History Agent) CakeOutput
  | .inl c => .inl (c ++ E)
  | .inr out => .inr ⟨D.slots, out⟩

theorem evalReplyAt_cons_of_lt {Agent : Type*} (e : Sigma (Query.Reply (Agent := Agent)))
    (history : History Agent) {k : ℕ} (hk : k < history.length) :
    evalReplyAt (e :: history) k = evalReplyAt history k := by
  simp [evalReplyAt, List.reverse_cons, List.getElem?_append_left, hk]

theorem evalReplyAt_cons_new {Agent : Type*} (history : History Agent) (agent : Agent)
    (cells : ℕ) (hle : history.length ≤ cells)
    (r : Query.Reply (gridEval agent cells history.length hle)) :
    evalReplyAt (⟨gridEval agent cells history.length hle, r⟩ :: history) history.length = r := by
  simp [evalReplyAt, gridEval, List.reverse_cons] <;> rfl

theorem evalReplyAt_append {Agent : Type*} (E c : History Agent) {k : ℕ} (hk : k < E.length) :
    evalReplyAt (c ++ E) k = evalReplyAt E k := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    rw [List.cons_append, evalReplyAt_cons_of_lt e (c ++ E) (k := k)
      (by simp only [List.length_append]; omega), ih]

theorem readVec_append {Agent : Type*} (cells : ℕ) (E c : History Agent)
    (hE : E.length = cells + 1) :
    readVec cells (c ++ E) = readVec cells E :=
  funext fun k => evalReplyAt_append E c (by have := k.isLt; omega)

theorem recordedCut_eval_cons {Agent : Type*} (history : History Agent) (agent : Agent)
    (cells k : ℕ) (hk : k ≤ cells) (r : Query.Reply (gridEval agent cells k hk))
    (target : ℝ) :
    recordedCut target (⟨gridEval agent cells k hk, r⟩ :: history) =
      recordedCut target history := by
  simp [recordedCut, gridEval]

theorem recordedCut_append {Agent : Type*} (E : History Agent)
    (hE : ∀ target, recordedCut target E = cakeStart) (c : History Agent) (target : ℝ) :
    recordedCut target (c ++ E) = recordedCut target c := by
  induction c with
  | nil => simpa [recordedCut] using hE target
  | cons e c ih =>
    rcases e with ⟨q, x⟩
    cases q with
    | eval a l r o => simp [recordedCut, ih]
    | cut a l amount => cases x <;> simp [recordedCut, ih]

/-- The eval phase: the first `s ≤ cells + 1` steps ask the grid evals, and their replies
are the true grid values of the identical valuation `w`. -/
theorem eval_phase {n cells : ℕ} (Φ : (Fin (cells + 1) → ℝ) → GridData n cells)
    {Agent : Type*} (agent : Agent) (w : Valuation) {oracle : Oracle Agent}
    (hvalid : Oracle.Valid oracle (fun _ : Agent => w)) :
    ∀ s, s ≤ cells + 1 → ∃ history : History Agent,
      (fullProtocol Φ agent).run oracle s = .inl history ∧ history.length = s ∧
      (∀ k, k < s → evalReplyAt history k = w.value 0 (grid cells k)) ∧
      ∀ target, recordedCut target history = cakeStart := by
  intro s
  induction s with
  | zero =>
    intro _
    exact ⟨[], rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ s ih =>
    intro hs
    obtain ⟨history, hrun, hlength, hvals, hrec⟩ := ih (by omega)
    have hle : history.length ≤ cells := by omega
    refine ⟨⟨gridEval agent cells history.length hle,
      oracle history (gridEval agent cells history.length hle)⟩ :: history, ?_, by simp [hlength],
      ?_, ?_⟩
    · rw [Protocol.run, hrun]
      simp only [Protocol.advance, fullProtocol, dif_pos hle]
    · intro k hk
      rcases Nat.lt_or_ge k s with hlt | hge
      · rw [evalReplyAt_cons_of_lt _ history (k := k) (by omega)]
        exact hvals k hlt
      · have hk' : k = history.length := by omega
        subst hk'
        rw [evalReplyAt_cons_new history agent cells hle]
        exact gridEval_reply_eq hvalid history agent cells history.length hle
    · intro target
      rw [recordedCut_eval_cons]
      exact hrec target

/-- After the eval transcript `E`, the full protocol's next step is the cut phase of
`D.plan`, re-tagged by `liftOutcome`. -/
theorem fullProtocol_append {n cells : ℕ} (Φ : (Fin (cells + 1) → ℝ) → GridData n cells)
    {Agent : Type*} (agent : Agent) (c : History Agent) {E : History Agent}
    (hlen : E.length = cells + 1) (hrec : ∀ target, recordedCut target E = cakeStart)
    {D : GridData n cells} (hD : Φ (readVec cells E) = D) :
    fullProtocol Φ agent (c ++ E) =
      Sum.map id (fun o => (⟨D.slots, o⟩ : CakeOutput)) ((D.plan.protocol agent) c) := by
  have hgt : ¬ (c ++ E).length ≤ cells := by
    simp only [List.length_append, not_le]
    omega
  have hidx : (c ++ E).length - (cells + 1) = c.length := by
    simp only [List.length_append]
    omega
  unfold fullProtocol
  rw [dif_neg hgt, hidx, readVec_append cells E c hlen, hD]
  simp only [GridPlan.protocol, cutProtocol, recordedCut_append E hrec]
  cases D.plan.schedule[c.length]? <;> rfl

/-- The full protocol's run after the eval phase is the cut phase of `D.plan`, run with the
oracle shifted past the eval transcript. -/
theorem fullProtocol_run_cut {n cells : ℕ}
    (Φ : (Fin (cells + 1) → ℝ) → GridData n cells) {Agent : Type*} (agent : Agent)
    {oracle : Oracle Agent} {E : History Agent}
    (hE : (fullProtocol Φ agent).run oracle (cells + 1) = .inl E)
    (hlen : E.length = cells + 1) (hrec : ∀ target, recordedCut target E = cakeStart)
    {D : GridData n cells} (hD : Φ (readVec cells E) = D) (t : ℕ) :
    (fullProtocol Φ agent).run oracle (cells + 1 + t) =
      liftOutcome E D ((D.plan.protocol agent).run (fun c q => oracle (c ++ E) q) t) := by
  induction t with
  | zero =>
    rw [Nat.add_zero, hE]
    rfl
  | succ t ih =>
    show Protocol.advance (fullProtocol Φ agent) oracle
        ((fullProtocol Φ agent).run oracle (cells + 1 + t)) =
      liftOutcome E D (Protocol.advance (D.plan.protocol agent) (fun c q => oracle (c ++ E) q)
        ((D.plan.protocol agent).run (fun c q => oracle (c ++ E) q) t))
    rw [ih]
    generalize (D.plan.protocol agent).run (fun c q => oracle (c ++ E) q) t = r
    rcases r with c | o
    · rcases hp : (D.plan.protocol agent) c with q | o
      · simp [Protocol.advance, liftOutcome, hp, fullProtocol_append Φ agent c hlen hrec hD]
      · simp [Protocol.advance, liftOutcome, hp, fullProtocol_append Φ agent c hlen hrec hD]
    · simp [Protocol.advance, liftOutcome]

/-- Eval-then-cut uniform protocol for identical valuations. For every identical profile
`fun _ => w` and valid oracle, the full protocol halts after at most `⌈8/ε⌉₊ + 2n + 1` steps
with the complete, balanced output of the uniform wiring theorem. -/
theorem full_uniform_protocol {n : ℕ} (positive : 0 < n) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ Φ : (Fin (⌈8 / epsilon⌉₊ + 1) → ℝ) → GridData n ⌈8 / epsilon⌉₊,
      ∀ (w : Valuation) (reader : Fin n) {oracle : Oracle (Fin n)},
        Oracle.Valid oracle (fun _ : Fin n => w) →
        ∃ steps : ℕ, ∃ cuts : Fin ((Φ (gridVec ⌈8 / epsilon⌉₊ w)).slots + 1) → Point,
          steps ≤ ⌈8 / epsilon⌉₊ + 2 * n + 1 ∧
          (fullProtocol Φ reader).HaltsAt oracle steps
            ⟨(Φ (gridVec ⌈8 / epsilon⌉₊ w)).slots, cuts⟩ ∧
          Monotone cuts ∧ (cuts 0 : ℝ) = 0 ∧ (cuts (Fin.last _) : ℝ) = 1 ∧
          (∀ agent, (owned (Φ (gridVec ⌈8 / epsilon⌉₊ w)).label agent).card ≤ 2 ∧
            shareValue (Φ (gridVec ⌈8 / epsilon⌉₊ w)).label cuts w agent =
              (Φ (gridVec ⌈8 / epsilon⌉₊ w)).commonValue) ∧
          (∀ agent, |shareLength (Φ (gridVec ⌈8 / epsilon⌉₊ w)).label cuts agent
              - 1 / (n : ℝ)| ≤ epsilon / 2) ∧
          ∀ first second,
            |shareLength (Φ (gridVec ⌈8 / epsilon⌉₊ w)).label cuts first
              - shareLength (Φ (gridVec ⌈8 / epsilon⌉₊ w)).label cuts second| ≤ epsilon := by
  obtain ⟨Φ, hΦ⟩ := exists_uniform_cake_query_upper positive hepsilon
  refine ⟨Φ, fun w reader oracle hvalid => ?_⟩
  obtain ⟨E, hE, hlen, hvals, hrec⟩ := eval_phase Φ reader w hvalid (⌈8 / epsilon⌉₊ + 1) le_rfl
  have hreadD : readVec ⌈8 / epsilon⌉₊ E = gridVec ⌈8 / epsilon⌉₊ w :=
    funext fun k => hvals k.val k.isLt
  have hvalid' : Oracle.Valid (fun (c : History (Fin n)) (q : Query (Fin n)) => oracle (c ++ E) q)
      (fun _ : Fin n => w) :=
    fun c q => hvalid (c ++ E) q
  obtain ⟨queries, cuts, hq, hhalts, hmono, hstart, hfinish, hvalues, hshare, hpair⟩ :=
    hΦ w w rfl reader hvalid'
  have hcut := fullProtocol_run_cut Φ reader hE hlen hrec
    (D := Φ (gridVec ⌈8 / epsilon⌉₊ w)) (by rw [hreadD]) (queries + 1)
  unfold Protocol.HaltsAt at hhalts
  rw [hhalts] at hcut
  refine ⟨⌈8 / epsilon⌉₊ + 1 + (queries + 1), cuts, by omega, ?_, hmono, hstart, hfinish,
    hvalues, hshare, hpair⟩
  unfold Protocol.HaltsAt
  rw [hcut]
  rfl


end BalancedFairDivision.Addendum.CakeRWUniformFull
