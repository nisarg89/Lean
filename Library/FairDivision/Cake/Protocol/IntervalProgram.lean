import FairDivision.Cake.RobertsonWebb

/-! Finite interval-query programs and chronological prefix traces. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake

open FairDivision.Cake

/-- Query trees with a continuation for every permitted type of reply. -/
inductive IntervalProgram (n : ℕ) (α : Type) where
  | done (result : α)
  | ask (q : RobertsonWebb.Query (Agent n)) (next : q.Reply → IntervalProgram n α)

namespace IntervalProgram

def bind {n : ℕ} {α β : Type} (p : IntervalProgram n α)
    (next : α → IntervalProgram n β) : IntervalProgram n β :=
  match p with
  | .done a => next a
  | .ask q k => .ask q (fun answer => bind (k answer) next)

instance {n : ℕ} : Monad (IntervalProgram n) where
  pure := done
  bind := bind

def evalPrefix {n : ℕ} (i : Agent n) (x : Point) : IntervalProgram n ℝ :=
  .ask (.eval i 0 x x.2.1) .done

def cutPrefix {n : ℕ} (i : Agent n) (a : ℝ) : IntervalProgram n (Option Point) :=
  .ask (.cut i 0 a) .done

def queryAgents {n : ℕ} {α : Type} (query : Agent n → IntervalProgram n α) :
    List (Agent n) → (Agent n → α) → IntervalProgram n (Agent n → α)
  | [], current => .done current
  | i :: is, current => (query i).bind fun answer =>
    queryAgents query is (Function.update current i answer)

/-- Reachable return from any already collected public history. -/
def run {n : ℕ} {α : Type} (oracle : RobertsonWebb.Oracle (Agent n)) :
    IntervalProgram n α → RobertsonWebb.History (Agent n) → α × RobertsonWebb.History (Agent n)
  | .done result, h => (result, h)
  | .ask q next, h =>
      let reply := oracle h q
      (next reply).run oracle (⟨q, reply⟩ :: h)

@[simp] theorem run_bind {n : ℕ} {α β : Type}
    (oracle : RobertsonWebb.Oracle (Agent n)) (p : IntervalProgram n α)
    (next : α → IntervalProgram n β) (h : RobertsonWebb.History (Agent n)) :
    (p.bind next).run oracle h = (next (p.run oracle h).1).run oracle (p.run oracle h).2 := by
  induction p generalizing h with
  | done => rfl
  | ask q k ih => exact ih _ _

end IntervalProgram

def eventPoint {n : ℕ} : Sigma (RobertsonWebb.Query.Reply (Agent := Agent n)) → Option Point
  | ⟨.cut .., answer⟩ => answer
  | ⟨.eval .., _⟩ => none

def isCutEvent {n : ℕ} : Sigma (RobertsonWebb.Query.Reply (Agent := Agent n)) → Bool
  | ⟨.cut .., _⟩ => true
  | ⟨.eval .., _⟩ => false

def isEvalEvent {n : ℕ} : Sigma (RobertsonWebb.Query.Reply (Agent := Agent n)) → Bool
  | ⟨.cut .., _⟩ => false
  | ⟨.eval .., _⟩ => true

def BoundaryKnown {n : ℕ} (h : RobertsonWebb.History (Agent n)) (x : Point) : Prop :=
  x = 0 ∨ x = 1 ∨ ∃ event ∈ h, eventPoint event = some x

/-- Every new evaluation is from zero to a known boundary, and every cut
is a feasible prefix cut. Chronological legality is checked at each call. -/
inductive PrefixTrace {n : ℕ} (profile : RobertsonWebb.Profile (Agent n)) :
    RobertsonWebb.History (Agent n) → RobertsonWebb.History (Agent n) → Prop
  | nil (h) : PrefixTrace profile h h
  | eval {h g : RobertsonWebb.History (Agent n)} (i : Agent n) (x : Point) (hr : (0 : Point) ≤ x)
      (hx : BoundaryKnown h x)
      (tail : PrefixTrace profile
        (⟨.eval i 0 x hr, (profile i).value 0 x⟩ :: h) g) : PrefixTrace profile h g
  | cut {h g : RobertsonWebb.History (Agent n)} (i : Agent n) (amount : ℝ) (x : Point)
      (hx : RobertsonWebb.IsCut profile i 0 amount x)
      (tail : PrefixTrace profile (⟨.cut i 0 amount, some x⟩ :: h) g) : PrefixTrace profile h g

def AddedCuts {n : ℕ} (before after : RobertsonWebb.History (Agent n)) : ℕ :=
  (after.filter isCutEvent).length - (before.filter isCutEvent).length

def AddedEvals {n : ℕ} (before after : RobertsonWebb.History (Agent n)) : ℕ :=
  (after.filter isEvalEvent).length - (before.filter isEvalEvent).length

namespace PrefixTrace

theorem trans {n : ℕ} {profile : RobertsonWebb.Profile (Agent n)}
    {h g f : RobertsonWebb.History (Agent n)} (first : PrefixTrace profile h g)
    (second : PrefixTrace profile g f) : PrefixTrace profile h f := by
  induction first with
  | nil => exact second
  | eval i x hr hx _ ih => exact .eval i x hr hx (ih second)
  | cut i age x hx _ ih => exact .cut i age x hx (ih second)

theorem preserves {n : ℕ} {profile : RobertsonWebb.Profile (Agent n)}
    {h g : RobertsonWebb.History (Agent n)} (trace : PrefixTrace profile h g) :
    h <:+ g := by
  induction trace with
  | nil => exact List.suffix_rfl
  | eval i x hr _ _ ih =>
    exact (List.suffix_cons _ _).trans ih
  | cut i amount x hx _ ih =>
    exact (List.suffix_cons _ _).trans ih

theorem preservesKnown {n : ℕ} {profile : RobertsonWebb.Profile (Agent n)}
    {h g : RobertsonWebb.History (Agent n)} {x : Point} (trace : PrefixTrace profile h g)
    (known : BoundaryKnown h x) : BoundaryKnown g x := by
  rcases known with hl | hr | ⟨e, he, hx⟩
  · exact Or.inl hl
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr ⟨e, trace.preserves.subset he, hx⟩)

private theorem cuts_mono {n : ℕ} {profile : RobertsonWebb.Profile (Agent n)}
    {h g : RobertsonWebb.History (Agent n)} (trace : PrefixTrace profile h g) :
    (h.filter isCutEvent).length ≤ (g.filter isCutEvent).length := by
  obtain ⟨l, rfl⟩ := trace.preserves
  simp

private theorem evals_mono {n : ℕ} {profile : RobertsonWebb.Profile (Agent n)}
    {h g : RobertsonWebb.History (Agent n)} (trace : PrefixTrace profile h g) :
    (h.filter isEvalEvent).length ≤ (g.filter isEvalEvent).length := by
  obtain ⟨l, rfl⟩ := trace.preserves
  simp

theorem addedCuts_trans {n : ℕ} {profile : RobertsonWebb.Profile (Agent n)}
    {h g f : RobertsonWebb.History (Agent n)} (a : PrefixTrace profile h g)
    (b : PrefixTrace profile g f) :
    AddedCuts h f = AddedCuts h g + AddedCuts g f := by
  unfold AddedCuts
  have := a.cuts_mono
  have := b.cuts_mono
  omega

theorem addedEvals_trans {n : ℕ} {profile : RobertsonWebb.Profile (Agent n)}
    {h g f : RobertsonWebb.History (Agent n)} (a : PrefixTrace profile h g)
    (b : PrefixTrace profile g f) :
    AddedEvals h f = AddedEvals h g + AddedEvals g f := by
  unfold AddedEvals
  have := a.evals_mono
  have := b.evals_mono
  omega

end PrefixTrace

namespace IntervalProgram

theorem queryAgents_spec {n : ℕ} {α : Type} {profile : RobertsonWebb.Profile (Agent n)}
    (oracle : RobertsonWebb.Oracle (Agent n)) (query : Agent n → IntervalProgram n α)
    (check : Agent n → α → RobertsonWebb.History (Agent n) → Prop)
    (cuts evals : ℕ) (agents : List (Agent n))
    (start : RobertsonWebb.History (Agent n) → Prop)
    (hStart : ∀ h g, PrefixTrace profile h g → start h → start g)
    (hCheck : ∀ i a h g, PrefixTrace profile h g → check i a h → check i a g)
    (hQuery : ∀ i ∈ agents, ∀ h, start h → let result := (query i).run oracle h
      PrefixTrace profile h result.2 ∧ check i result.1 result.2 ∧
        AddedCuts h result.2 ≤ cuts ∧ AddedEvals h result.2 ≤ evals)
    (cache : Agent n → α) (h : RobertsonWebb.History (Agent n)) (hs : start h) :
    let result := (queryAgents query agents cache).run oracle h
    PrefixTrace profile h result.2 ∧
      (∀ i ∈ agents, check i (result.1 i) result.2) ∧
      (∀ i ∉ agents, result.1 i = cache i) ∧
      AddedCuts h result.2 ≤ agents.length * cuts ∧ AddedEvals h result.2 ≤ agents.length * evals := by
  induction agents generalizing cache h with
  | nil =>
    simp [queryAgents, run, AddedCuts, AddedEvals, PrefixTrace.nil]
  | cons i agents ih =>
    obtain ⟨ht, hc, hC, hE⟩ := hQuery i (by simp) h hs
    obtain ⟨ht', hc', hn', hC', hE'⟩ :=
      ih (fun j hj => hQuery j (List.mem_cons_of_mem _ hj))
        (Function.update cache i ((query i).run oracle h).1) ((query i).run oracle h).2
        (hStart _ _ ht hs)
    unfold queryAgents
    rw [run_bind]
    refine ⟨ht.trans ht', ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hmem : j ∈ agents
      · exact hc' j hmem
      · have hji := (List.mem_cons.mp hj).resolve_right hmem
        subst j
        simpa only [hn' i hmem, Function.update_self] using hCheck _ _ _ _ ht' hc
    · intro j hj
      have hmem : j ∉ agents := fun hh => hj (List.mem_cons_of_mem _ hh)
      have hne : j ≠ i := fun hj' => hj (List.mem_cons.mpr (Or.inl hj'))
      rw [hn' _ hmem, Function.update_of_ne hne]
    · rw [PrefixTrace.addedCuts_trans ht ht', List.length_cons, Nat.succ_mul]
      omega
    · rw [PrefixTrace.addedEvals_trans ht ht', List.length_cons, Nat.succ_mul]
      omega

end IntervalProgram

namespace IntervalProgram

theorem evalPrefix_spec {n : ℕ} (profile : RobertsonWebb.Profile (Agent n))
    (oracle : RobertsonWebb.Oracle (Agent n)) (valid : oracle.Valid profile)
    (h : RobertsonWebb.History (Agent n)) (i : Agent n) (x : Point)
    (known : BoundaryKnown h x) :
    let result := (evalPrefix i x).run oracle h
    PrefixTrace profile h result.2 ∧ result.1 = (profile i).value 0 x ∧
      AddedCuts h result.2 = 0 ∧ AddedEvals h result.2 = 1 := by
  have answer := valid h (.eval i 0 x x.2.1)
  change (oracle h (.eval i 0 x x.2.1) : ℝ) = (profile i).value 0 x at answer
  simp only [evalPrefix, run, answer]
  refine ⟨PrefixTrace.eval i x x.2.1 known (PrefixTrace.nil _), trivial, ?_, ?_⟩
  · simp [AddedCuts, isCutEvent]
  · simp only [AddedEvals, List.filter_cons, isEvalEvent, ite_true, List.length_cons,
      Nat.add_sub_cancel_left]

theorem cutPrefix_spec {n : ℕ} (profile : RobertsonWebb.Profile (Agent n))
    (oracle : RobertsonWebb.Oracle (Agent n)) (valid : oracle.Valid profile)
    (h : RobertsonWebb.History (Agent n)) (i : Agent n) (amount : ℝ)
    (feasible : ∃ x, RobertsonWebb.IsCut profile i 0 amount x) :
    let result := (cutPrefix i amount).run oracle h
    PrefixTrace profile h result.2 ∧ AddedCuts h result.2 = 1 ∧ AddedEvals h result.2 = 0 ∧
      ∃ x, result.1 = some x ∧ BoundaryKnown result.2 x ∧
        RobertsonWebb.IsCut profile i 0 amount x := by
  have answer := valid h (.cut i 0 amount)
  cases he : oracle h (.cut i 0 amount) with
  | none =>
    rw [he] at answer
    exact False.elim (answer feasible)
  | some x =>
    have sound : RobertsonWebb.IsCut profile i 0 amount x := by
      rw [he] at answer
      exact answer
    simp only [cutPrefix, run, he]
    refine ⟨PrefixTrace.cut i amount x sound (PrefixTrace.nil _), ?_, ?_, x, rfl, ?_, sound⟩
    · simp only [AddedCuts, List.filter_cons, isCutEvent, ite_true, List.length_cons,
        Nat.add_sub_cancel_left]
    · simp [AddedEvals, isEvalEvent]
    · exact Or.inr (Or.inr ⟨_, List.mem_cons_self .., rfl⟩)

end IntervalProgram

end FairDivision.Cake
