import FairDivision.Cake.Protocol.IntervalProgram

/-! Compile finite query trees into native deterministic Robertson–Webb controllers. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.IntervalProgram

open FairDivision.Cake Set

private def consume {n : ℕ} {α : Type} (p : IntervalProgram n α)
    (entry : Sigma (RobertsonWebb.Query.Reply (Agent := Agent n))) :
    IntervalProgram n α := by
  classical
  exact match p with
  | .done _ => p
  | .ask query next => if equal : entry.1 = query then next (equal ▸ entry.2) else p

private def remaining {n : ℕ} {α : Type} (p : IntervalProgram n α)
    (entry h : RobertsonWebb.History (Agent n)) : IntervalProgram n α :=
  (h.take (h.length - entry.length)).reverse.foldl consume p

private def step {n : ℕ} {α : Type} :
    IntervalProgram n α → RobertsonWebb.Query (Agent n) ⊕ α
  | .done answer => .inr answer
  | .ask query _ => .inl query

def compile {n : ℕ} {α : Type} (p : IntervalProgram n α) (entry : RobertsonWebb.History (Agent n)) :
    RobertsonWebb.Protocol (Agent n) α :=
  fun h => step (remaining p entry h)

def runFrom {n : ℕ} {α : Type} (controller : RobertsonWebb.Protocol (Agent n) α)
    (oracle : RobertsonWebb.Oracle (Agent n)) (entry : RobertsonWebb.History (Agent n)) :
    ℕ → RobertsonWebb.History (Agent n) ⊕ α
  | 0 => .inl entry
  | t + 1 => RobertsonWebb.Protocol.advance controller oracle (runFrom controller oracle entry t)

theorem runFrom_nil {n : ℕ} {α : Type} (controller : RobertsonWebb.Protocol (Agent n) α)
    (oracle : RobertsonWebb.Oracle (Agent n)) (t : ℕ) :
    runFrom controller oracle [] t = RobertsonWebb.Protocol.run controller oracle t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom, RobertsonWebb.Protocol.run, ih]

private theorem remaining_cons {n : ℕ} {α : Type} (p : IntervalProgram n α)
    (entry h : RobertsonWebb.History (Agent n)) (event : Sigma (RobertsonWebb.Query.Reply (Agent := Agent n)))
    (old : entry.length ≤ h.length) :
    remaining p entry (event :: h) = consume (remaining p entry h) event := by
  have length : (event :: h).length - entry.length = (h.length - entry.length) + 1 := by
    simp only [List.length_cons]
    omega
  unfold remaining
  rw [length, List.take_succ_cons, List.reverse_cons, List.foldl_append]
  rfl

private theorem compile_returns_after {n : ℕ} {α : Type}
    (p advancing : IntervalProgram n α) (oracle : RobertsonWebb.Oracle (Agent n))
    (entry h : RobertsonWebb.History (Agent n)) (t : ℕ)
    (active : runFrom (compile p entry) oracle entry t = .inl h)
    (exactProgram : remaining p entry h = advancing) (len : entry.length ≤ h.length) :
    let result := advancing.run oracle h
    ∃ u, t ≤ u ∧ runFrom (compile p entry) oracle entry u = .inl result.2 ∧
      compile p entry result.2 = .inr result.1 := by
  induction advancing generalizing t h with
  | done out =>
    exact ⟨t, le_rfl, active, by simp [compile, run, exactProgram, step]⟩
  | ask q next ih =>
    let reply := oracle h q
    let event : Sigma (RobertsonWebb.Query.Reply (Agent := Agent n)) := ⟨q, reply⟩
    have asked : compile p entry h = .inl q := by simp [compile, exactProgram, step]
    have extended : runFrom (compile p entry) oracle entry (t + 1) = .inl (event :: h) := by
      simp [runFrom, active, RobertsonWebb.Protocol.advance, asked, event, reply]
    have code : remaining p entry (event :: h) = next reply := by
      rw [remaining_cons p entry h event len, exactProgram]
      simp [consume, event]
    obtain ⟨u, later, stopped, output⟩ := ih reply (event :: h) (t + 1) extended code
      (len.trans (Nat.le_succ _))
    exact ⟨u, (Nat.le_succ t).trans later, stopped, output⟩

theorem compile_return {n : ℕ} {α : Type} (p : IntervalProgram n α)
    (oracle : RobertsonWebb.Oracle (Agent n)) (entry : RobertsonWebb.History (Agent n)) :
    let result := p.run oracle entry
    ∃ t, runFrom (compile p entry) oracle entry t = .inl result.2 ∧
      compile p entry result.2 = .inr result.1 := by
  obtain ⟨u, _, stopped, output⟩ := compile_returns_after p p oracle entry entry 0 rfl
    (by simp [remaining]) le_rfl
  exact ⟨u, stopped, output⟩

private theorem future_active_extends {n : ℕ} {α : Type}
    (p : RobertsonWebb.Protocol (Agent n) α) (oracle : RobertsonWebb.Oracle (Agent n))
    (entry h : RobertsonWebb.History (Agent n)) {now later : ℕ}
    (active : runFrom p oracle entry now = .inl h) (ordered : now ≤ later) :
    ∀ {g}, runFrom p oracle entry later = .inl g → h <:+ g := by
  induction later, ordered using Nat.le_induction with
  | base =>
    intro g hit
    rw [active] at hit
    cases hit
    exact List.suffix_rfl
  | succ later ordered ih =>
    intro g hit
    cases previous : runFrom p oracle entry later with
    | inr out =>
      simp [runFrom, previous, RobertsonWebb.Protocol.advance] at hit
    | inl before =>
      cases next : p before with
      | inr out => simp [runFrom, previous, RobertsonWebb.Protocol.advance, next] at hit
      | inl q =>
        have eq : (⟨q, oracle before q⟩ : Sigma _) :: before = g := by
          simpa only [runFrom, previous, RobertsonWebb.Protocol.advance, next, Sum.inl.injEq]
            using hit
        rw [← eq]
        exact (ih previous).trans (List.suffix_cons _ _)

private theorem halted_absorbing {n : ℕ} {α : Type}
    (p : RobertsonWebb.Protocol (Agent n) α) (oracle : RobertsonWebb.Oracle (Agent n))
    (entry : RobertsonWebb.History (Agent n)) {now later : ℕ} {out : α}
    (halted : runFrom p oracle entry now = .inr out) (ordered : now ≤ later) :
    runFrom p oracle entry later = .inr out := by
  induction later, ordered using Nat.le_induction with
  | base => exact halted
  | succ later _ ih => rw [runFrom, ih, RobertsonWebb.Protocol.advance]

theorem compile_active_suffix {n : ℕ} {α : Type} (p : IntervalProgram n α)
    (oracle : RobertsonWebb.Oracle (Agent n)) (entry : RobertsonWebb.History (Agent n)) {t : ℕ} {h : RobertsonWebb.History (Agent n)}
    (active : runFrom (compile p entry) oracle entry t = .inl h) :
    entry <:+ h ∧ h <:+ (p.run oracle entry).2 := by
  refine ⟨future_active_extends (compile p entry) oracle entry entry rfl (Nat.zero_le _) active, ?_⟩
  obtain ⟨u, reached, stop⟩ := compile_return p oracle entry
  have le : t ≤ u := by
    by_contra! past
    have halted : runFrom (compile p entry) oracle entry (u + 1) = .inr (p.run oracle entry).1 :=
      by simp [runFrom, reached, RobertsonWebb.Protocol.advance, stop]
    rw [halted_absorbing (compile p entry) oracle entry halted past] at active
    cases active
  exact future_active_extends (compile p entry) oracle entry h active le reached

end FairDivision.Cake.IntervalProgram
