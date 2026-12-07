import Lax218471Proofs.Runs
import Lax218471.PolynomialTime
import Mathlib.Data.Finset.Lattice.Fold

/-!
The single-transition push-count argument is adapted from
Lax759944Proofs.TMToRam.Safety (registered source 134e398cef46599371df99f10c9007bc34ba3868).
Here it is used directly for ordinary finite TM2 runs, without a RAM compiler.
-/

namespace Lax218471Proofs.OutputBounds

open Turing Lax218471.PolynomialTime Polynomial

/-- Maximum number of pushes to one selected stack along an execution path
inside one atomic statement. -/
def pushBudget (tm : FinTM2) (target : tm.K) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → ℕ
  | .push k _ q =>
      (if target = k then 1 else 0) + pushBudget tm target q
  | .peek _ _ q | .pop _ _ q | .load _ q => pushBudget tm target q
  | .branch _ yes no =>
      max (pushBudget tm target yes) (pushBudget tm target no)
  | .goto _ | .halt => 0

/-- Worst per-transition push count for a fixed stack of a fixed machine. -/
noncomputable def machinePushBudget (tm : FinTM2) (k : tm.K) : ℕ := by
  letI := tm.ΛFin
  exact Finset.univ.sup fun l => pushBudget tm k (tm.m l)

theorem pushBudget_le_machinePushBudget (tm : FinTM2) (k : tm.K)
    (l : tm.Λ) :
    pushBudget tm k (tm.m l) ≤ machinePushBudget tm k := by
  letI := tm.ΛFin
  exact Finset.le_sup (f := fun l => pushBudget tm k (tm.m l))
    (Finset.mem_univ l)

/-- One atomic statement grows a stack by at most its syntactic push budget. -/
theorem stepAux_stack_length_le (tm : FinTM2)
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (s : tm.σ)
    (S : ∀ k, List (tm.Γ k)) (target : tm.K) :
    ((TM2.stepAux q s S).stk target).length ≤
      (S target).length + pushBudget tm target q := by
  letI : DecidableEq tm.K := tm.kDecidableEq
  induction q generalizing s S with
  | push k f q ih =>
      specialize ih s (Function.update S k (f s :: S k))
      by_cases h : target = k
      · subst target
        rw [Function.update_self] at ih
        simpa [pushBudget, Nat.add_assoc] using ih
      · rw [Function.update_of_ne h] at ih
        simpa [pushBudget, h] using ih
  | peek k f q ih => simpa [pushBudget] using ih (f s (S k).head?) S
  | pop k f q ih =>
      have htail := ih (f s (S k).head?) (Function.update S k (S k).tail)
      simp only [TM2.stepAux]
      by_cases h : target = k
      · subst target
        rw [Function.update_self] at htail
        have hlen : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
        simp only [pushBudget]
        omega
      · rw [Function.update_of_ne h] at htail
        simpa [pushBudget] using htail
  | load f q ih => simpa [pushBudget] using ih (f s) S
  | branch f yes no ihy ihn =>
      cases hf : f s
      · have h := ihn s S
        simp [TM2.stepAux, hf, pushBudget]
        exact h.trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)
      · have h := ihy s S
        simp [TM2.stepAux, hf, pushBudget]
        exact h.trans (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  | goto f => simp [TM2.stepAux, pushBudget]
  | halt => simp [TM2.stepAux, pushBudget]

theorem run_length (tm : FinTM2) {a b : tm.Cfg} {n : ℕ}
    (h : Runs tm.step a b n) (k : tm.K) :
    (b.stk k).length ≤ (a.stk k).length + n * machinePushBudget tm k := by
  induction h with
  | refl => simp
  | @cons a b c n hab hbc ih =>
      cases a with
      | mk l v stk =>
          cases l with
          | none => simp [FinTM2.step, TM2.step] at hab
          | some l =>
              have hb : TM2.stepAux (tm.m l) v stk = b := Option.some.inj hab
              have hs := stepAux_stack_length_le tm (tm.m l) v stk k
              have hp := pushBudget_le_machinePushBudget tm k l
              rw [hb] at hs
              simp only [Nat.add_mul, Nat.one_mul]
              omega

theorem output_length (tm : FinTM2) (xs : List (tm.Γ tm.k₀))
    (ys : List (tm.Γ tm.k₁)) (bound : ℕ)
    (h : TM2OutputsInTime tm xs (some ys) bound) :
    ys.length ≤ xs.length + bound * machinePushBudget tm tm.k₁ := by
  have hr := run_length tm (Runs.of_iterate h.evals_in_steps) tm.k₁
  have hi (k : tm.K) : ((initList tm xs).stk k).length ≤ xs.length := by
    simp only [initList]
    split
    · rename_i he; subst k; rfl
    · simp
  have hm := Nat.mul_le_mul_right (machinePushBudget tm tm.k₁) h.steps_le_m
  have hh := hr.trans (Nat.add_le_add (hi tm.k₁) hm)
  simpa [haltList] using hh

theorem polytime_size {α β A B : Type} {ea : α → List A} {eb : β → List B} {f : α → β}
    (h : Polytime ea eb f) : ∃ p : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ p.eval (ea a).length := by
  obtain ⟨m⟩ := h
  refine ⟨X + m.time * C (machinePushBudget m.tm m.tm.k₁), ?_⟩
  intro a
  have hh := output_length m.tm _ _ _ (m.outputsFun a)
  simpa using hh

def implementation {α β A : Type} {ea : α → List A} {eb : β → List A} {f : α → β}
    (m : TM2ComputableInPolyTime ea eb f) : Implementation (Graph ea eb f) where
  toTM2ComputableAux := m.toTM2ComputableAux
  time := m.time
  correct := by
    intro x y h
    obtain ⟨a, rfl, rfl⟩ := h
    exact ⟨m.outputsFun a⟩

theorem graph_realizable {α β A : Type} {ea : α → List A} {eb : β → List A} {f : α → β}
    (h : Polytime ea eb f) : Nonempty (Implementation (Graph ea eb f)) := by
  obtain ⟨m⟩ := h
  exact ⟨implementation m⟩

end Lax218471Proofs.OutputBounds
