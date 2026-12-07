import ArithmeticPrograms.Machines.ClockedTM2
import Mathlib.Data.Fintype.BigOperators

/-!
# Exact clean exits for the finite clock wrapper

Cleanup enumerates the fixed finite stack index type, leaving only the public
output stack. It applies to arbitrary source contents, including interrupted
runs. Its cost is the number of private symbols plus one test per stack and
one final finite-control reset.


-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.ClockedTM2

open Turing Lax218471Proofs

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]
  [Inhabited A] [Inhabited B]
  (computer : TM2ComputableAux A B)

local instance cleanupSourceStackFinite : Fintype computer.tm.K := computer.tm.kFin
local instance cleanupSourceLabelFinite : Fintype computer.tm.Λ := computer.tm.ΛFin
local instance cleanupSourceControlFinite : Fintype computer.tm.σ := computer.tm.σFin

abbrev StackData := ∀ k, List (Alphabet computer k)

def clearCfg (i : Fin (Fintype.card (Stack computer) + 1))
    (v : Control computer) (s : StackData computer) : Cfg computer :=
  ⟨some (.clear i), v, s⟩

def privateMass (s : StackData computer) : ℕ :=
  ∑ k : Stack computer, if k = .inr .output then 0 else (s k).length

theorem privateMass_clear_add (s : StackData computer)
    (k : Stack computer) (hk : k ≠ .inr .output) :
    privateMass computer (Function.update s k []) + (s k).length =
      privateMass computer s := by
  classical
  let f : Stack computer → ℕ := fun j =>
    if j = .inr .output then 0 else (s j).length
  have heq : (fun j : Stack computer =>
      if j = .inr .output then 0 else
        (Function.update s k [] j).length) = Function.update f k 0 := by
    funext j
    by_cases hj : j = k
    · subst j
      simp [f, hk]
    · simp [f, hj]
  have hold := Finset.sum_update_of_mem (Finset.mem_univ k) f (f k)
  have hnew := Finset.sum_update_of_mem (Finset.mem_univ k) f 0
  simp only [Function.update_eq_self] at hold
  change (∑ j : Stack computer,
      if j = .inr .output then 0 else
        (Function.update s k [] j).length) + (s k).length =
      ∑ j : Stack computer, f j
  rw [heq, hnew]
  have hfk : f k = (s k).length := by simp only [f, hk, ite_false]
  rw [hfk] at hold
  omega

/-- Clear one selected private stack, including its final empty-stack test. -/
theorem clear_one
    (i : Fin (Fintype.card (Stack computer) + 1))
    (hi : i.val < Fintype.card (Stack computer))
    (v : Control computer) (s : StackData computer)
    (hk : (Fintype.equivFin (Stack computer)).symm ⟨i.val, hi⟩ ≠
      .inr .output) :
    let k := (Fintype.equivFin (Stack computer)).symm ⟨i.val, hi⟩
    Runs (machine computer).step (clearCfg computer i v s)
      (⟨some (cleanupNext computer i hi),
        (v.1, {v.2 with found := false}),
        Function.update s k []⟩ : Cfg computer)
      ((s k).length + 1) := by
  classical
  let k := (Fintype.equivFin (Stack computer)).symm ⟨i.val, hi⟩
  have hcode : code computer (.clear i) =
      .pop k (fun state head => (state.1, {state.2 with found := head.isSome}))
        (.branch (fun state => state.2.found)
          (.goto (fun _ => .clear i))
          (.goto (fun _ => cleanupNext computer i hi))) := by
    simp only [code, dif_pos hi, if_neg hk]
    rfl
  change Runs (machine computer).step _ _ _
  have aux : ∀ (xs : List (Alphabet computer k))
      (v : Control computer) (s : StackData computer), s k = xs →
      Runs (machine computer).step (clearCfg computer i v s)
        (⟨some (cleanupNext computer i hi),
          (v.1, {v.2 with found := false}),
          Function.update s k []⟩ : Cfg computer)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro v s hs
        apply Runs.one
        change some (TM2.stepAux (code computer (.clear i)) v s) = _
        rw [hcode]
        simp only [TM2.stepAux, hs, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false]
    | cons a rest ih =>
        intro v s hs
        let v' : Control computer := (v.1, {v.2 with found := true})
        let s' := Function.update s k rest
        have hstep : (machine computer).step (clearCfg computer i v s) =
            some (clearCfg computer i v' s') := by
          change some (TM2.stepAux (code computer (.clear i)) v s) = _
          rw [hcode]
          simp only [TM2.stepAux, hs, List.head?_cons, List.tail_cons,
            Option.isSome_some, Bool.cond_true]
          rfl
        have htail := ih v' s' (by simp [s'])
        have hrun := Runs.cons hstep htail
        simpa [v', s', Function.update_idem] using hrun
  exact aux (s k) v s rfl

private theorem clear_skip_output
    (i : Fin (Fintype.card (Stack computer) + 1))
    (hi : i.val < Fintype.card (Stack computer))
    (v : Control computer) (s : StackData computer)
    (hk : (Fintype.equivFin (Stack computer)).symm ⟨i.val, hi⟩ =
      .inr .output) :
    Runs (machine computer).step (clearCfg computer i v s)
      (⟨some (cleanupNext computer i hi), v, s⟩ : Cfg computer) 1 := by
  apply Runs.one
  change some (TM2.stepAux (code computer (.clear i)) v s) = _
  simp only [code, dif_pos hi, if_pos hk, TM2.stepAux]

/-- A complete cleanup run reaches precisely Mathlib's normal halt boundary.
No assumption about the interrupted source stacks is used. -/
theorem cleanup_from
    (i : ℕ) (hi : i ≤ Fintype.card (Stack computer))
    (v : Control computer) (s : StackData computer)
    (hprior : ∀ k : Stack computer,
      (Fintype.equivFin (Stack computer) k).val < i →
      k ≠ .inr .output → s k = []) :
    ∃ steps ≤ privateMass computer s +
        (Fintype.card (Stack computer) - i) + 1,
      Runs (machine computer).step
        (clearCfg computer ⟨i, by omega⟩ v s)
        (haltList (machine computer) (s (.inr .output))) steps := by
  classical
  let N := Fintype.card (Stack computer)
  generalize hr : N - i = remaining
  induction remaining using Nat.strong_induction_on generalizing i v s with
  | h remaining ih =>
      by_cases hend : i = N
      · subst i
        have hclean : ∀ k : Stack computer,
            k ≠ .inr .output → s k = [] := by
          intro k hk
          apply hprior k _ hk
          exact (Fintype.equivFin (Stack computer) k).isLt
        refine ⟨1, by omega, Runs.one ?_⟩
        have hstack : s =
            (haltList (machine computer) (s (.inr .output))).stk := by
          funext k
          by_cases hk : k = .inr .output
          · subst k
            simp [haltList, machine]
          · simp [haltList, machine, hk, hclean k hk]
        have hstop : ¬ N < Fintype.card (Stack computer) := by
          dsimp only [N]
          omega
        change some (TM2.stepAux
          (code computer (.clear ⟨N, by omega⟩)) v s) =
            some (haltList (machine computer) (s (.inr .output)))
        simp only [code, hstop, ↓reduceDIte, TM2.stepAux]
        exact congrArg
          (fun contents : StackData computer =>
            some (⟨none, initialControl computer, contents⟩ : Cfg computer)) hstack
      · have hil : i < N := by omega
        let idx : Fin (N + 1) := ⟨i, by omega⟩
        let k : Stack computer :=
          (Fintype.equivFin (Stack computer)).symm ⟨i, hil⟩
        have hki : (Fintype.equivFin (Stack computer) k).val = i := by
          simp [k]
        have hnext : N - (i + 1) < remaining := by omega
        by_cases hk : k = .inr .output
        · have hprior' : ∀ j : Stack computer,
              (Fintype.equivFin (Stack computer) j).val < i + 1 →
              j ≠ .inr .output → s j = [] := by
            intro j hj hjo
            by_cases hjold : (Fintype.equivFin (Stack computer) j).val < i
            · exact hprior j hjold hjo
            · have hjk : j = k := by
                apply (Fintype.equivFin (Stack computer)).injective
                apply Fin.ext
                omega
              exact False.elim (hjo (hjk.trans hk))
          obtain ⟨steps, hsteps, hrun⟩ := ih (N - (i + 1)) hnext
            (i + 1) (by omega) v s hprior' rfl
          have hfirst := clear_skip_output computer idx hil v s hk
          refine ⟨1 + steps, by omega, ?_⟩
          simpa [clearCfg, cleanupNext, idx, N] using hfirst.trans hrun
        · let v' : Control computer := (v.1, {v.2 with found := false})
          let s' := Function.update s k []
          have hprior' : ∀ j : Stack computer,
              (Fintype.equivFin (Stack computer) j).val < i + 1 →
              j ≠ .inr .output → s' j = [] := by
            intro j hj hjo
            by_cases hjk : j = k
            · subst j
              simp [s']
            · have hjold : (Fintype.equivFin (Stack computer) j).val < i := by
                have hne : (Fintype.equivFin (Stack computer) j).val ≠ i := by
                  intro heq
                  apply hjk
                  apply (Fintype.equivFin (Stack computer)).injective
                  exact Fin.ext (heq.trans hki.symm)
                omega
              simpa [s', hjk] using hprior j hjold hjo
          obtain ⟨steps, hsteps, hrun⟩ := ih (N - (i + 1)) hnext
            (i + 1) (by omega) v' s' hprior' rfl
          have hfirst := clear_one computer idx hil v s hk
          have hmass := privateMass_clear_add computer s k hk
          have hout : s' (.inr .output) = s (.inr .output) := by
            simp [s', Ne.symm hk]
          refine ⟨(s k).length + 1 + steps, ?_, ?_⟩
          · dsimp [s'] at hsteps
            omega
          · simpa [clearCfg, cleanupNext, idx, N, v', s', hout,
              Nat.add_assoc] using hfirst.trans hrun

/-- The exit invoked by every wrapper branch has no precondition on its
private contents and leaves the public output untouched. -/
theorem cleanup_run (v : Control computer) (s : StackData computer) :
    ∃ steps ≤ privateMass computer s + Fintype.card (Stack computer) + 1,
      Runs (machine computer).step
        (⟨some (cleanupStart computer), v, s⟩ : Cfg computer)
        (haltList (machine computer) (s (.inr .output))) steps := by
  simpa [cleanupStart, clearCfg] using
    cleanup_from computer 0 (Nat.zero_le _) v s
      (by intro k hk; omega)

end

end FairDivision.Optimization.ClockedTM2
