import Lax218471Proofs.Compiler
import Lax218471Proofs.RoutineMachine

set_option backward.isDefEq.respectTransparency false

/-! Per-subroutine argument bounds for the existing finite-machine compiler.
Different library entries may receive different input/output size bounds.
The compiled routine is exactly `Compiler.routine`; neither the bounds nor
the input are used when choosing its finite code. -/

namespace Lax218471Proofs.PointwiseCompiler

open Turing Lax218471.Subroutine Lax218471.Programs Lax218471.PolynomialTime
open Lax218471.Substitution
open Polynomial

variable {K A σ I : Type} [DecidableEq K]

/-- The source instruction count is unchanged. Only call-size accounting is
refined from one global bound to one bound per library entry. -/
inductive Executes (R : I → List A → List A → Prop) (size : I → ℕ) :
    Program K A σ I → Store (fun _ : K => A) σ → Store (fun _ : K => A) σ → ℕ → Prop
  | atom (o) (s) : Executes R size (.atom o) s (o.apply s) 1
  | call (i) (port) (s) (y) : R i (s.stk port) y →
      (s.stk port).length ≤ size i → y.length ≤ size i →
      Executes R size (.call i port) s ⟨s.state, Function.update s.stk port y⟩ 1
  | seq {p q s u t a b} : Executes R size p s u a → Executes R size q u t b →
      Executes R size (.seq p q) s t (a + b)
  | branch_true {p q s t a} {b : σ → Bool} : b s.state = true →
      Executes R size p s t a → Executes R size (.branch b p q) s t (a + 1)
  | branch_false {p q s t a} {b : σ → Bool} : b s.state = false →
      Executes R size q s t a → Executes R size (.branch b p q) s t (a + 1)
  | loop_false {p s} {b : σ → Bool} : b s.state = false →
      Executes R size (.loop b p) s s 1
  | loop_true {p s u t a c} {b : σ → Bool} : b s.state = true →
      Executes R size p s u a → Executes R size (.loop b p) u t c →
      Executes R size (.loop b p) s t (a + c + 1)

variable {R : I → List A → List A → Prop}

theorem Executes.mono {size size' : I → ℕ} {p : Program K A σ I}
    {s t : Store (fun _ : K => A) σ} {n : ℕ}
    (h : Executes R size p s t n) (hsize : ∀ i, size i ≤ size' i) :
    Executes R size' p s t n := by
  induction h with
  | atom o s => exact .atom o s
  | call i port s y hr hx hy => exact .call i port s y hr (hx.trans (hsize i)) (hy.trans (hsize i))
  | seq _ _ hp hq => exact .seq hp hq
  | branch_true hb _ hp => exact .branch_true hb hp
  | branch_false hb _ hp => exact .branch_false hb hp
  | loop_false hb => exact .loop_false hb
  | loop_true hb _ _ hp hq => exact .loop_true hb hp hq

theorem Executes.of_uniform {size n : ℕ} {p : Program K A σ I}
    {s t : Store (fun _ : K => A) σ}
    (h : Lax218471.Programs.Executes R size p s t n) :
    Executes R (fun _ => size) p s t n := by
  induction h with
  | atom o s => exact .atom o s
  | call i port s y hr hx hy => exact .call i port s y hr hx hy
  | seq _ _ hp hq => exact .seq hp hq
  | branch_true hb _ hp => exact .branch_true hb hp
  | branch_false hb _ hp => exact .branch_false hb hp
  | loop_false hb => exact .loop_false hb
  | loop_true hb _ _ hp hq => exact .loop_true hb hp hq

variable [Fintype A] [Inhabited A] (lib : ∀ i, Implementation (R i))

/-- Sum over the finite program's call sites, evaluating each library
polynomial at its own argument bound. No finiteness assumption on `I` is
needed, since a fixed program mentions finitely many entries. -/
noncomputable def overhead (size : I → ℕ) : Program K A σ I → ℕ
  | .atom _ => 1
  | .call i _ => (lib i).time.eval (size i) + 4 * size i + 4
  | .seq p q => overhead size p + overhead size q
  | .branch _ p q => overhead size p + overhead size q + 1
  | .loop _ p => overhead size p + 1

theorem overhead_uniform (size : ℕ) (p : Program K A σ I) :
    overhead lib (fun _ => size) p = (Compiler.overhead lib p).eval size := by
  induction p with
  | atom o => simp [overhead, Compiler.overhead]
  | call i port => simp [overhead, Compiler.overhead]
  | seq p q hp hq => simp [overhead, Compiler.overhead, hp, hq]
  | branch b p q hp hq => simp [overhead, Compiler.overhead, hp, hq]
  | loop b p hp => simp [overhead, Compiler.overhead, hp]

/-- Actual execution of the existing compiled routine, with distinct size
bounds for graph subroutines and small-record subroutines. -/
theorem correct {p : Program K A σ I} {size : I → ℕ} {n : ℕ}
    {s t : Store (fun _ : K => A) σ} (h : Executes R size p s t n) :
    ∃ m ≤ n * overhead lib size p, (Compiler.routine lib p).Executes s t m := by
  induction h with
  | atom o s => exact ⟨1, by simp [overhead], Atom.executes o s⟩
  | call i port s y hr hx hy =>
      obtain ⟨htm⟩ := (lib i).correct (s.stk port) y hr
      have hrun := Call.executes (lib i).toTM2ComputableAux port s y htm.steps
        (Runs.of_iterate htm.evals_in_steps)
      refine ⟨_, ?_, hrun⟩
      have ht := htm.steps_le_m
      have hp := PolynomialBounds.eval_mono (lib i).time hx
      simp only [overhead, one_mul]
      omega
  | @seq p q s u t a b hp hq ihp ihq =>
      obtain ⟨m, hm, hrp⟩ := ihp
      obtain ⟨n, hn, hrq⟩ := ihq
      refine ⟨m + n, ?_, RoutineComposition.seq_executes _ _ hrp hrq⟩
      simp only [overhead]
      nlinarith
  | @branch_true p q s t a b hb hp ih =>
      obtain ⟨m, hm, hr⟩ := ih
      refine ⟨m + 1, ?_, RoutineControl.branch_true b _ _ hb hr⟩
      simp only [overhead]
      nlinarith
  | @branch_false p q s t a b hb hq ih =>
      obtain ⟨m, hm, hr⟩ := ih
      refine ⟨m + 1, ?_, RoutineControl.branch_false b _ _ hb hr⟩
      simp only [overhead]
      nlinarith
  | loop_false hb =>
      refine ⟨1, ?_, RoutineControl.loop_false _ _ _ hb⟩
      simp [overhead]
  | @loop_true p s u t a c b hb hp hloop ihp ihloop =>
      obtain ⟨m, hm, hrp⟩ := ihp
      obtain ⟨n, hn, hrloop⟩ := ihloop
      refine ⟨m + n + 1, ?_, RoutineControl.loop_true b _ hb hrp hrloop⟩
      simp only [overhead] at hn ⊢
      nlinarith

variable [Fintype K] [Fintype σ]

/-- The same finite machine works for every assignment of per-library
bounds. These bounds certify executions; they are not machine inputs. -/
theorem outputs (p : Program K A σ I) (input output : K) (initial : σ)
    (size : I → ℕ) (xs ys : List A) (n : ℕ)
    (h : Executes R size p (ioStore input initial xs) (ioStore output initial ys) n) :
    Nonempty (TM2OutputsInTime
      (RoutineMachine.machine (Compiler.routine lib p) input output initial)
      xs (some ys) (n * overhead lib size p)) := by
  obtain ⟨m, hm, hr⟩ := correct lib h
  obtain ⟨htm⟩ := RoutineMachine.outputs (Compiler.routine lib p) input output initial xs ys m hr
  exact ⟨{ htm with steps_le_m := htm.steps_le_m.trans hm }⟩

/-- Existential packaging fixes the library implementations and finite
machine before all input-dependent size bounds and source executions. -/
theorem compile (library : ∀ i, Nonempty (Implementation (R i)))
    (p : Program K A σ I) (input output : K) (initial : σ) :
    ∃ (machine : FinTM2) (inputAlphabet : machine.Γ machine.k₀ ≃ A)
      (outputAlphabet : machine.Γ machine.k₁ ≃ A) (cost : (I → ℕ) → ℕ),
      ∀ (size : I → ℕ) (xs ys : List A) (n : ℕ),
        Executes R size p (ioStore input initial xs) (ioStore output initial ys) n →
        Nonempty (TM2OutputsInTime machine (xs.map inputAlphabet.symm)
          (some (ys.map outputAlphabet.symm)) (n * cost size)) := by
  let chosen := fun i => Classical.choice (library i)
  refine ⟨RoutineMachine.machine (Compiler.routine chosen p) input output initial,
    Equiv.refl _, Equiv.refl _, fun size => overhead chosen size p, ?_⟩
  intro size xs ys n h
  change Nonempty (TM2OutputsInTime
    (RoutineMachine.machine (Compiler.routine chosen p) input output initial)
    (xs.map id) (some (ys.map id)) (n * overhead chosen size p))
  rw [List.map_id, List.map_id]
  exact outputs chosen p input output initial size xs ys n h

end Lax218471Proofs.PointwiseCompiler
