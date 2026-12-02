import FairDivision.Definitions

/-! Value-oracle decision trees with replay under agreement of queried entries. -/

set_option autoImplicit false

namespace FairDivision.Query.ValueOracle

abbrev Valuation (n m : ℕ) := Fin n → Finset (Fin m) → ℝ
abbrev Query (n m : ℕ) := Fin n × Finset (Fin m)

inductive ValueProgram (n m : ℕ) (α : Type) where
  | done (output : α)
  | ask (agent : Fin n) (items : Finset (Fin m)) (next : ℝ → ValueProgram n m α)

namespace ValueProgram

noncomputable def run {n m : ℕ} {α : Type} (v : Valuation n m) :
    ValueProgram n m α → α × List (Query n m)
  | .done output => (output, [])
  | .ask agent items next =>
      let result := run v (next (v agent items))
      (result.1, (agent, items) :: result.2)

theorem run_eq_of_agree {n m : ℕ} {α : Type} (p : ValueProgram n m α)
    (v w : Valuation n m)
    (agree : ∀ query ∈ (p.run v).2, w query.1 query.2 = v query.1 query.2) :
    p.run w = p.run v := by
  induction p with
  | done output => rfl
  | ask agent items next ih =>
    simp only [run] at agree ⊢
    rw [agree (agent, items) (by simp)]
    rw [ih (v agent items) (fun query hquery => agree query (by simp [hquery]))]

theorem run_eq_of_agree_take {n m budget : ℕ} {α : Type}
    (program : ValueProgram n m α) (reference alternative : Valuation n m)
    (capped : (program.run alternative).2.length ≤ budget)
    (agree : ∀ query ∈ (program.run reference).2.take budget,
      alternative query.1 query.2 = reference query.1 query.2) :
    program.run alternative = program.run reference := by
  induction budget generalizing program with
  | zero =>
    cases program with
    | done output => rfl
    | ask agent items next => simp [ValueProgram.run] at capped
  | succ budget ih =>
    cases program with
    | done output => rfl
    | ask agent items next =>
      have sameAnswer : alternative agent items = reference agent items :=
        agree (agent, items) (by simp [ValueProgram.run])
      have tailAgree : ∀ query ∈ ((next (reference agent items)).run reference).2.take budget,
          alternative query.1 query.2 = reference query.1 query.2 := by
        intro query queried
        exact agree query (by
          simpa only [ValueProgram.run, List.take_succ_cons] using
            List.mem_cons_of_mem (agent, items) queried)
      simp only [ValueProgram.run, sameAnswer, List.length_cons, Nat.succ_le_succ_iff] at capped ⊢
      rw [ih _ capped tailAgree]

end ValueProgram

def NormalizedMonotone {n m : ℕ} (v : Valuation n m) : Prop :=
  ∀ agent, v agent ∅ = 0 ∧ Monotone (v agent)

end FairDivision.Query.ValueOracle
