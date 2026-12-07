import Lax218471.Programs
import Lax218471Proofs.Atom
import Lax218471Proofs.RoutineControl
import Lax218471Proofs.CallSimulation
import Lax218471Proofs.PolynomialBounds
import Mathlib.Tactic.Linarith

namespace Lax218471Proofs.Compiler

open Turing Lax218471.Subroutine Lax218471.Programs Lax218471.PolynomialTime Polynomial

variable {K A σ I : Type} [DecidableEq K] [Fintype A] [Inhabited A]
variable {R : I → List A → List A → Prop} (lib : ∀ i, Implementation (R i))

noncomputable def routine : Program K A σ I → Routine (fun _ : K => A) σ
  | .atom o => Atom.routine o
  | .call i port => Call.routine (lib i).toTM2ComputableAux port
  | .seq p q => RoutineComposition.seq (routine p) (routine q)
  | .branch b p q => RoutineControl.branch b (routine p) (routine q)
  | .loop b p => RoutineControl.loop b (routine p)

noncomputable def overhead : Program K A σ I → Polynomial ℕ
  | .atom _ => 1
  | .call i _ => (lib i).time + 4 * X + 4
  | .seq p q => overhead p + overhead q
  | .branch _ p q => overhead p + overhead q + 1
  | .loop _ p => overhead p + 1

theorem correct {p : Program K A σ I} {size n : ℕ} {s t : Store (fun _ : K => A) σ}
    (h : Executes R size p s t n) :
    ∃ m ≤ n * (overhead lib p).eval size, (routine lib p).Executes s t m := by
  induction h with
  | atom o s => exact ⟨1, by simp [overhead], Atom.executes o s⟩
  | call i port s y hr hx hy =>
      obtain ⟨htm⟩ := (lib i).correct (s.stk port) y hr
      have hrun := Call.executes (lib i).toTM2ComputableAux port s y htm.steps
        (Runs.of_iterate htm.evals_in_steps)
      refine ⟨_, ?_, hrun⟩
      have ht := htm.steps_le_m
      have hp := PolynomialBounds.eval_mono (lib i).time hx
      simp only [overhead, one_mul, eval_add, eval_mul, eval_ofNat, eval_X]
      omega
  | @seq p q s u t a b hp hq ihp ihq =>
      obtain ⟨m, hm, hrp⟩ := ihp
      obtain ⟨n, hn, hrq⟩ := ihq
      refine ⟨m + n, ?_, RoutineComposition.seq_executes _ _ hrp hrq⟩
      simp only [overhead, eval_add]
      nlinarith
  | @branch_true p q s t a b hb hp ih =>
      obtain ⟨m, hm, hr⟩ := ih
      refine ⟨m + 1, ?_, RoutineControl.branch_true b _ _ hb hr⟩
      simp only [overhead, eval_add, eval_one]
      nlinarith
  | @branch_false p q s t a b hb hq ih =>
      obtain ⟨m, hm, hr⟩ := ih
      refine ⟨m + 1, ?_, RoutineControl.branch_false b _ _ hb hr⟩
      simp only [overhead, eval_add, eval_one]
      nlinarith
  | loop_false hb =>
      refine ⟨1, ?_, RoutineControl.loop_false _ _ _ hb⟩
      simp [overhead]
  | @loop_true p s u t a c b hb hp hloop ihp ihloop =>
      obtain ⟨m, hm, hrp⟩ := ihp
      obtain ⟨n, hn, hrloop⟩ := ihloop
      refine ⟨m + n + 1, ?_, RoutineControl.loop_true b _ hb hrp hrloop⟩
      simp only [overhead, eval_add, eval_one] at hn ⊢
      nlinarith

end Lax218471Proofs.Compiler
