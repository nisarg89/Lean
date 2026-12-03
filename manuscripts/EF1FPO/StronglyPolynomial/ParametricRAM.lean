import EF1FPO.StronglyPolynomial.Parametric
import OAI.Optimization.LinearProgramming.RAM.Code

/-! A bounded executable cursor for exact parameter replay and its fixed-access accumulator. -/

set_option autoImplicit false

namespace EF1FPO.V5ParametricRAM

open V5Parametric
open OAI.Optimization.LinearProgramming.RAM

inductive Step (σ : Type) where
  | halt (answer : Bool)
  | fixed (next : σ)
  | root (r : ℚ) (positive : 0 < r) (resume : Bool → σ)

def budgetStep {σ : Type} (scale total : ℚ) (resume : Bool → σ) : Step σ :=
  if h : 0 < scale * total then
    .root (positiveSumRoot scale total) (inv_pos.mpr h) resume
  else .fixed (resume false)

structure Outcome where
  answer : Option Bool
  best : ℚ
  calls : ℕ
  steps : ℕ
  deriving Repr

def keep (best r : ℚ) (accepted : Bool) : ℚ := if accepted then max best r else best

/-- Tail recursion follows only the selected continuation; `none` distinguishes exhausted fuel. -/
def drive {σ : Type} (advance : σ → Step σ) (query : ℚ → Bool) :
    ℕ → σ → ℚ → ℕ → ℕ → Outcome
  | 0, s, best, calls, steps =>
    let ans := match advance s with
      | .halt b => some b
      | _ => none
    ⟨ans, best, calls, steps⟩
  | n + 1, s, best, calls, steps =>
    match advance s with
    | .halt b => ⟨some b, best, calls, steps⟩
    | .fixed next => drive advance query n next best calls (steps + 1)
    | .root r _ resume =>
      let b := query r
      drive advance query n (resume b) (keep best r b) (calls + 1) (steps + 1)

def run {σ : Type} (advance : σ → Step σ) (query : ℚ → Bool) (n : ℕ) (s : σ) : Outcome :=
  drive advance query n s 0 0 0

/-- `stepCost` includes cursor dispatch and fuel handling. The last inspection
    sees a halt or detects that no transition budget remains. -/
def Outcome.cost (o : Outcome) (stepCost decisionCost updateCost : ℕ) : ℕ :=
  (o.steps + 1) * stepCost + o.calls * (decisionCost + updateCost)

def Complete {σ : Type} (advance : σ → Step σ) (n : ℕ) (s : σ) : Prop :=
  ∀ query : ℚ → Bool, (run advance query n s).answer.isSome = true

/-- Specification only. `drive` never constructs this tree. -/
noncomputable def unroll {σ : Type} (advance : σ → Step σ) : ℕ → σ → Tree
  | 0, s => .leaf (match advance s with | .halt b => b | _ => false)
  | n + 1, s =>
    match advance s with
    | .halt b => .leaf b
    | .fixed next => .fixed true (unroll advance n next) (.leaf false)
    | .root r h resume => .root r h (unroll advance n (resume true))
        (unroll advance n (resume false))

noncomputable def evaluateReal {σ : Type} (advance : σ → Step σ) (n : ℕ) (s : σ)
    (t : ℝ) : Bool := (run advance (fun r => decide ((r : ℝ) < t)) n s).answer.getD false

def evaluate {σ : Type} (advance : σ → Step σ) (n : ℕ) (s : σ) (t : ℚ) : Bool :=
  (run advance (fun r => decide (r < t)) n s).answer.getD false

def initBest (best : ℕ) : Block := .op (.const best 0)

def updateBest (best root zeroReg verdict : ℕ) : Block :=
  .branch (.scalarLT zeroReg verdict)
    (.branch (.scalarLT best root) (.op (.copy best root)) .skip) .skip


theorem budgetStep_correct {σ : Type} (scale total t : ℚ) (ht : 0 < t)
    (resume : Bool → σ) :
    (match budgetStep scale total resume with
      | .fixed s => s | .root r _ k => k (decide (r < t)) | .halt _ => resume false) =
      resume (decide (1 < scale * t * total)) := by
  by_cases hp : 0 < scale * total
  · simp only [budgetStep, dite_eq_left hp, positiveSumRoot, inv_lt_iff_one_lt_mul₀' hp,
      mul_right_comm scale total t]
  · simp only [budgetStep, dite_eq_right hp]
    have hmul := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) ht.le
    rw [mul_right_comm scale total t] at hmul
    simp [show ¬1 < scale * t * total from not_lt_of_ge (hmul.trans zero_le_one)]

private def foldBest (best : ℚ) (trace : List (ℚ × Bool)) : ℚ :=
  trace.foldl (fun x p => keep x p.1 p.2) best

private theorem refine_run {σ : Type} (advance : σ → Step σ) (query : ℚ → Bool)
    (n : ℕ) (s : σ) (best : ℚ) (calls steps : ℕ) :
    let out := drive advance query n s best calls steps
    let ref := (unroll advance n s).run query
    out.answer.getD false = ref.answer ∧ out.best = foldBest best ref.probes ∧
      out.calls = calls + ref.probes.length ∧ out.steps = steps + ref.steps := by
  induction n generalizing s best calls steps with
  | zero => cases h : advance s <;> simp [drive, unroll, h, Tree.run, foldBest]
  | succ n ih =>
    cases h : advance s with
    | halt b => simp [drive, unroll, h, Tree.run, foldBest]
    | fixed next =>
      simpa [drive, unroll, h, Tree.run, Run.tick, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih next best calls (steps + 1)
    | root r hp resume =>
      cases hb : query r <;>
        simpa [drive, unroll, h, hb, Tree.run, Run.record, Run.tick, foldBest,
          Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (resume (query r)) (keep best r (query r)) (calls + 1) (steps + 1)

private theorem drive_congr {σ : Type} (advance : σ → Step σ) {q q' : ℚ → Bool}
    (h : ∀ r, 0 < r → q r = q' r) (n : ℕ) (s : σ) (best : ℚ) (calls steps : ℕ) :
    drive advance q n s best calls steps = drive advance q' n s best calls steps := by
  induction n generalizing s best calls steps with
  | zero => rfl
  | succ n ih =>
    cases e : advance s with
    | halt _ => simp [drive, e]
    | fixed next => simpa only [drive, e] using ih next best calls (steps + 1)
    | root r hr resume =>
      simpa only [drive, e, h r hr] using
        (ih (resume (q' r)) (keep best r (q' r)) (calls + 1) (steps + 1))

private theorem run_answer (tree : Tree) (query : ℚ → Bool) :
    (tree.run query).answer = tree.evalWith query := by
  induction tree with
  | leaf _ => rfl
  | fixed b yes no hy hn => cases b <;> simp [Tree.run, Tree.evalWith, Run.tick, hy, hn]
  | root r hr yes no hy hn => cases e : query r <;>
      simp [Tree.run, Tree.evalWith, e, Run.record, Run.tick, hy, hn]

private theorem foldBest_le {b r : ℚ} {ps : List (ℚ × Bool)} (hb : b ≤ r)
    (hp : ∀ s, (s, true) ∈ ps → s ≤ r) : foldBest b ps ≤ r := by
  induction ps generalizing b with
  | nil => exact hb
  | cons p ps ih =>
    obtain ⟨s, accepted⟩ := p
    apply ih _ (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    cases accepted
    · exact hb
    · exact max_le hb (hp s List.mem_cons_self)

private theorem le_foldBest (b : ℚ) (ps : List (ℚ × Bool)) : b ≤ foldBest b ps := by
  induction ps generalizing b with
  | nil => exact le_rfl
  | cons p ps ih =>
    obtain ⟨s, accepted⟩ := p
    have h : b ≤ keep b s accepted := by
      cases accepted
      · exact le_rfl
      · exact le_max_left _ _
    exact h.trans (ih _)

private theorem mem_le_foldBest {r : ℚ} {ps : List (ℚ × Bool)}
    (hm : (r, true) ∈ ps) (b : ℚ) : r ≤ foldBest b ps := by
  induction ps generalizing b with
  | nil => simp at hm
  | cons p ps ih =>
    rcases List.mem_cons.mp hm with he | ht
    · subst p
      exact (le_max_right b r).trans (le_foldBest _ ps)
    · exact ih ht _

theorem exact {σ : Type} (advance : σ → Step σ) (n : ℕ) (s : σ)
    (complete : Complete advance n s) (query : ℚ → Bool)
    (oracle : ∀ r : ℚ, 0 < r → query r = evaluate advance n s r)
    (T : ℝ) (hT : 0 < T)
    (closed : ∀ t : ℝ, 0 < t → (evaluateReal advance n s t = true ↔ t ≤ T)) :
    let out := run advance query n s
    out.answer = some false ∧ (out.best : ℝ) = T := by
  let tree := unroll advance n s
  have hmodel (q : ℚ → Bool) : (run advance q n s).answer.getD false = tree.evalWith q :=
    (refine_run advance q n s 0 0 0).1.trans (run_answer tree q)
  have hclosed (t : ℝ) (ht : 0 < t) : tree.evalReal t = true ↔ t ≤ T := by
    rw [← show evaluateReal advance n s t = tree.evalReal t from hmodel _]
    exact closed t ht
  have horacle (r : ℚ) (hr : 0 < r) : query r = tree.eval r :=
    (oracle r hr).trans (hmodel _)
  have hs : run advance query n s = run advance tree.eval n s :=
    drive_congr advance horacle n s 0 0 0
  obtain ⟨r, _, he, hm, hmax⟩ := exactEndpoint tree T hT hclosed
  obtain ⟨U, hU, hright⟩ := realizedRight tree T hT hclosed
  let t := (T + U) / 2
  have ht : T < t := by dsimp [t]; linarith
  have htu : t < U := by dsimp [t]; linarith
  have hfalse : (tree.run tree.eval).answer = false := by
    rw [hright t ht htu]
    cases heval : tree.evalReal t
    · rfl
    · exact ((not_le_of_gt ht) ((hclosed t (hT.trans ht)).mp heval)).elim
  obtain ⟨hans, hbest, _, _⟩ := refine_run advance tree.eval n s 0 0 0
  change (run advance tree.eval n s).answer.getD false = _ at hans
  change (run advance tree.eval n s).best = _ at hbest
  have hr : 0 ≤ r := by exact_mod_cast (show (0 : ℝ) ≤ (r : ℝ) by rw [he]; exact hT.le)
  have heq : foldBest 0 (tree.run tree.eval).probes = r :=
    le_antisymm (foldBest_le hr hmax) (mem_le_foldBest hm 0)
  change (run advance query n s).answer = some false ∧ _
  rw [hs]
  constructor
  · rw [hfalse] at hans
    have hComplete := complete tree.eval
    cases hd : (run advance tree.eval n s).answer with
    | none => simp [hd] at hComplete
    | some b => simpa [hd] using hans
  · exact (congrArg (fun x : ℚ => (x : ℝ)) (hbest.trans heq)).trans he

private theorem unroll_height {σ : Type} (advance : σ → Step σ) (n : ℕ) (s : σ) :
    (unroll advance n s).height ≤ n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases h : advance s with
    | halt b => simp [unroll, h, V5Parametric.Tree.height]
    | fixed next => simpa [unroll, h, V5Parametric.Tree.height] using ih next
    | root r hr resume =>
      simpa [unroll, h, V5Parametric.Tree.height, max_le_iff] using And.intro (ih (resume true)) (ih (resume false))

theorem charged {σ : Type} (advance : σ → Step σ) (query : ℚ → Bool) (n : ℕ) (s : σ)
    (A D K : ℕ) :
    let out := run advance query n s
    out.calls ≤ out.steps ∧ out.steps ≤ n ∧ out.cost A D K ≤ (n + 1) * A + n * (D + K) := by
  let tree := unroll advance n s
  obtain ⟨_, _, hc, hs⟩ := refine_run advance query n s 0 0 0
  change (run advance query n s).calls = _ at hc
  change (run advance query n s).steps = _ at hs
  have h₁ : (run advance query n s).calls ≤ (run advance query n s).steps := by
    simpa [hc, hs] using (pathBound tree query).1
  have h₂ : (run advance query n s).steps ≤ n := by
    simpa [hs] using (pathBound tree query).2.trans (unroll_height advance n s)
  exact ⟨h₁, h₂, Nat.add_le_add (Nat.mul_le_mul_right A (Nat.succ_le_succ h₂))
    (Nat.mul_le_mul_right (D + K) (h₁.trans h₂))⟩

private theorem safe_put (m : Memory ℚ) (P : ℚ → Prop) (hs : ∀ j, P (m.data j))
    (a : ℕ) (x : ℚ) (hx : P x) : ∀ j, P ((m.putData a x).data j) := by
  intro j
  by_cases e : j = a
  · subst j; simpa [Memory.putData] using hx
  · simpa [Memory.putData, Function.update_of_ne e] using hs j

theorem initBest_correct (best : ℕ) (m : Memory ℚ) (P : ℚ → Prop)
    (hs : ∀ j, P (m.data j)) (hz : P 0) :
    Block.Eval (fun u => ∀ j, P (u.data j)) (initBest best) m 1 (m.putData best 0) :=
  .op hs (safe_put m P hs best 0 hz) (fun _ => rfl)

theorem updateBest_correct (best root zeroReg verdict : ℕ) (m : Memory ℚ) (P : ℚ → Prop)
    (hs : ∀ j, P (m.data j)) (hz : m.data zeroReg = 0) (b : Bool)
    (hb : m.data verdict = if b then 1 else 0) :
    ∃ k ≤ 5, ∃ u, Block.Eval (fun x => ∀ j, P (x.data j))
      (updateBest best root zeroReg verdict) m k u ∧
      u.data best = keep (m.data best) (m.data root) b ∧
      (∀ j, j ≠ best → u.data j = m.data j) ∧ u.index = m.index := by
  cases b with
  | false =>
    refine ⟨1, by decide, m, ?_, rfl, fun _ _ => rfl, rfl⟩
    exact .branchFalse (by simp [Cond.test, hz, hb]) (.skip hs)
  | true =>
    have hv : (Cond.scalarLT zeroReg verdict).test m = true := by simp [Cond.test, hz, hb]
    by_cases h : m.data best < m.data root
    · let u := m.putData best (m.data root)
      refine ⟨5, le_rfl, u, ?_, ?_, ?_, rfl⟩
      · exact .branchTrue hv (.branchTrue (by simp [Cond.test, h])
          (.op hs (safe_put m P hs best (m.data root) (hs root)) (fun _ => rfl)))
      · simp [u, Memory.putData, keep, max_eq_right h.le]
      · intro j hj
        simp [u, Memory.putData, Function.update_of_ne hj]
    · refine ⟨3, by decide, m, ?_, ?_, fun _ _ => rfl, rfl⟩
      · exact .branchTrue hv (.branchFalse (by simp [Cond.test, h]) (.skip hs))
      · simp [keep, max_eq_left (le_of_not_gt h)]


/-- One active transition, including replay's accumulator effect. -/
def move {σ : Type} (query : ℚ → Bool) (best : ℚ) : Step σ → Option (σ × ℚ)
  | .halt _ => none
  | .fixed next => some (next, best)
  | .root r _ resume =>
    let b := query r
    some (resume b, keep best r b)

/-- The caller supplies native guard and body code. The body must isolate any
ordinary decision call from the suspended cursor and establish the next relation. -/
structure LoopSpec {σ : Type} (advance : σ → Step σ) (query : ℚ → Bool)
    (guard : Cond) (body : Block) (charge : ℕ)
    (P : ℚ → Prop) (Rep : σ → ℚ → Memory ℚ → Prop) : Prop where
  guard_correct : ∀ s x m, Rep s x m → guard.test m = (move query x (advance s)).isSome
  body_correct : ∀ s x m s' x', Rep s x m → (∀ j, P (m.data j)) →
    move query x (advance s) = some (s', x') →
    ∃ k ≤ charge, ∃ u, Block.Eval (fun z => ∀ j, P (z.data j)) body m k u ∧ Rep s' x' u

def replayBlock (best : ℕ) (guard : Cond) (body : Block) : Block :=
  .seq (initBest best) (.loop guard body)


private theorem native_finish {σ : Type} (advance : σ → Step σ) (query : ℚ → Bool)
    (guard : Cond) (body : Block) (C : ℕ) (P : ℚ → Prop)
    (Rep : σ → ℚ → Memory ℚ → Prop) (spec : LoopSpec advance query guard body C P Rep)
    (n : ℕ) (s : σ) (x : ℚ) (calls steps : ℕ) (m : Memory ℚ) (b : Bool)
    (hs : ∀ j, P (m.data j)) (hrep : Rep s x m)
    (h : advance s = .halt b) :
    ∃ k ≤ n * (C + 2) + 1, ∃ u, Block.Eval (fun z => ∀ j, P (z.data j))
      (.loop guard body) m k u ∧
      ∃ sf, advance sf = .halt b ∧ Rep sf (drive advance query n s x calls steps).best u := by
  have hg : guard.test m = false := by
    simpa [move, h] using spec.guard_correct s x m hrep
  refine ⟨1, by omega, m, .loopFalse hg hs, s, h, ?_⟩
  cases n <;> simpa [drive, h] using hrep

private theorem native_loop {σ : Type} (advance : σ → Step σ) (query : ℚ → Bool)
    (guard : Cond) (body : Block) (C : ℕ) (P : ℚ → Prop)
    (Rep : σ → ℚ → Memory ℚ → Prop) (spec : LoopSpec advance query guard body C P Rep)
    (n : ℕ) (s : σ) (x : ℚ) (calls steps : ℕ) (m : Memory ℚ) (b : Bool)
    (hs : ∀ j, P (m.data j)) (hrep : Rep s x m)
    (hhalt : (drive advance query n s x calls steps).answer = some b) :
    ∃ k ≤ n * (C + 2) + 1, ∃ u, Block.Eval (fun z => ∀ j, P (z.data j))
      (.loop guard body) m k u ∧
      ∃ sf, advance sf = .halt b ∧ Rep sf (drive advance query n s x calls steps).best u := by
  induction n generalizing s x calls steps m with
  | zero =>
    cases h : advance s <;> simp [drive, h] at hhalt
    exact native_finish advance query guard body C P Rep spec 0 s x calls steps m b hs hrep
      (by simpa [hhalt] using h)
  | succ n ih =>
    have advanceLoop (s' : σ) (x' : ℚ) (d : ℕ)
        (hm : move query x (advance s) = some (s', x'))
        (ha : (drive advance query n s' x' d (steps + 1)).answer = some b)
        (hb : (drive advance query (n + 1) s x calls steps).best =
          (drive advance query n s' x' d (steps + 1)).best) :
        ∃ k ≤ (n + 1) * (C + 2) + 1, ∃ u, Block.Eval (fun z => ∀ j, P (z.data j))
          (.loop guard body) m k u ∧
          ∃ sf, advance sf = .halt b ∧ Rep sf (drive advance query (n+1) s x calls steps).best u := by
      have hg : guard.test m = true := by simpa [hm] using spec.guard_correct s x m hrep
      obtain ⟨k₁, hk₁, v, hstep, hv⟩ := spec.body_correct s x m s' x' hrep hs hm
      obtain ⟨k₂, hk₂, u, htail, sf, hsf, hu⟩ := ih s' x' d (steps + 1) v
        hstep.safe_end hv ha
      refine ⟨1+k₁+1+k₂, ?_, u, .loopTrue hg hstep htail, sf, hsf, ?_⟩
      · rw [Nat.add_mul]
        omega
      · rw [hb]; exact hu
    cases h : advance s with
    | halt a =>
      have hab : a = b := by simpa [drive, h] using hhalt
      exact native_finish advance query guard body C P Rep spec (n + 1) s x calls steps m b hs hrep
        (hab ▸ h)
    | fixed s' =>
      apply advanceLoop s' x calls (by simp [move, h])
      · simpa [drive, h] using hhalt
      · simp [drive, h]
    | root r hr resume =>
      apply advanceLoop (resume (query r)) (keep x r (query r)) (calls + 1) (by simp [move, h])
      · simpa [drive, h] using hhalt
      · simp [drive, h]

theorem replayBlock_correct {σ : Type} (advance : σ → Step σ) (query : ℚ → Bool)
    (best : ℕ) (guard : Cond) (body : Block) (C : ℕ) (P : ℚ → Prop)
    (Rep : σ → ℚ → Memory ℚ → Prop) (spec : LoopSpec advance query guard body C P Rep)
    (n : ℕ) (s : σ) (m : Memory ℚ) (b : Bool)
    (hs : ∀ j, P (m.data j)) (hz : P 0) (hrep : Rep s 0 (m.putData best 0))
    (hhalt : (run advance query n s).answer = some b) :
    ∃ k ≤ n * (C + 2) + 2, ∃ u, Block.Eval (fun z => ∀ j, P (z.data j))
      (replayBlock best guard body) m k u ∧
      ∃ sf, advance sf = .halt b ∧ Rep sf (run advance query n s).best u := by
  have hinit := initBest_correct best m P hs hz
  obtain ⟨k, hk, u, hloop, he⟩ := native_loop advance query guard body C P Rep spec
    n s 0 0 0 (m.putData best 0) b hinit.safe_end hrep hhalt
  exact ⟨1+k, by omega, u, hinit.seq hloop, he⟩

end EF1FPO.V5ParametricRAM
