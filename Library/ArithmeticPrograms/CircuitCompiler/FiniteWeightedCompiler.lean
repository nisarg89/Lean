import ArithmeticPrograms.Machines.FinitePointwiseRuntime
import Lax218471Proofs.CallSimulation
import Lax218471Proofs.RoutineMachine

/-!
# Structured compilation with the actual cost of each literal call

A subroutine may have a useful quantitative time ruler in dimensions and bit
length that is much smaller than its generic univariate polynomial at the
length of an expanded persistent frame. Keep that actual ruler in each call
witness. The structured compiler below uses the existing atom, call, sequence,
branch and loop physical routines. There is no new machine simulation.

The charged time of a call includes its actual callee bound and all four
physical input/output transfers. The library is fixed independently of the
input. Finite private alphabets remain attached to every compiled machine.
Source writing only; no Lean execution or validation accompanied this file.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.FiniteWeightedCompiler

open Turing Lax218471.Subroutine Lax218471.Programs Lax218471.PolynomialTime
open Lax218471.Substitution Lax218471Proofs
open FairDivision.Optimization.FiniteTM2

/-- Only actual finite-machine code and its private alphabet witnesses.
No coarse univariate polynomial is needed to select a call routine. -/
structure FiniteAux (A : Type) extends TM2ComputableAux A A where
  workingAlphabetFinite : ∀ k, Fintype (toTM2ComputableAux.tm.Γ k)

variable {A : Type}

def FiniteAux.ofImplementation {R : List A → List A → Prop}
    (computer : FiniteImplementation R) : FiniteAux A where
  toTM2ComputableAux := computer.toImplementation.toTM2ComputableAux
  workingAlphabetFinite := computer.workingAlphabetFinite

def FiniteAux.ofFiniteComputer {α β : Type} {ea : α → List A} {eb : β → List A}
    {f : α → β} (computer : FiniteComputer ea eb f) : FiniteAux A where
  toTM2ComputableAux := computer.toTM2ComputableInPolyTime.toTM2ComputableAux
  workingAlphabetFinite := computer.workingAlphabetFinite

/-- A pointwise computer supplies its literal code, rather than a derived
polynomial evaluated on a possibly enlarged wrapper frame. -/
def FiniteAux.ofComputer {α β : Type} {ea : α → List A} {eb : β → List A}
    {f : α → β} {bound : α → ℕ}
    (computer : FinitePointwiseRuntime.Computer ea eb f bound) : FiniteAux A where
  toTM2ComputableAux := computer.toTM2ComputableAux
  workingAlphabetFinite := computer.workingAlphabetFinite

/-- Exact transfer charge proved by the existing physical call routine. -/
def callCharge (time : ℕ) (source answer : List A) : ℕ :=
  time + 2 * source.length + 2 * answer.length + 4

section Structured

variable {K σ I : Type} [DecidableEq K]

/-- Executions with actual literal call witnesses. This uses the same finite
program syntax as the original compiler. Source-local atoms cost one, and
branch/loop guards cost one. -/
inductive WeightedExecutes (library : I → FiniteAux A) :
    Program K A σ I → Store (fun _ : K => A) σ →
      Store (fun _ : K => A) σ → ℕ → Prop
  | atom (o) (s) : WeightedExecutes library (.atom o) s (o.apply s) 1
  | call (i) (port) (s) (answer) (time : ℕ)
      (run : TM2OutputsInTime (library i).tm
        ((s.stk port).map (library i).inputAlphabet.symm)
        (some (answer.map (library i).outputAlphabet.symm)) time) :
      WeightedExecutes library (.call i port) s
        ⟨s.state, Function.update s.stk port answer⟩
        (callCharge time (s.stk port) answer)
  | seq {p q s u t a b} :
      WeightedExecutes library p s u a → WeightedExecutes library q u t b →
      WeightedExecutes library (.seq p q) s t (a + b)
  | branch_true {p q s t a} {b : σ → Bool} : b s.state = true →
      WeightedExecutes library p s t a →
      WeightedExecutes library (.branch b p q) s t (a + 1)
  | branch_false {p q s t a} {b : σ → Bool} : b s.state = false →
      WeightedExecutes library q s t a →
      WeightedExecutes library (.branch b p q) s t (a + 1)
  | loop_false {p s} {b : σ → Bool} : b s.state = false →
      WeightedExecutes library (.loop b p) s s 1
  | loop_true {p s u t a c} {b : σ → Bool} : b s.state = true →
      WeightedExecutes library p s u a →
      WeightedExecutes library (.loop b p) u t c →
      WeightedExecutes library (.loop b p) s t (a + c + 1)

variable [Fintype A] [Inhabited A]

/-- The five existing physical constructors, selected from finite code.
Neither source words nor time rulers participate in this construction. -/
noncomputable def routine (library : I → FiniteAux A) :
    Program K A σ I → Routine (fun _ : K => A) σ
  | .atom o => Atom.routine o
  | .call i port => Call.routine (library i).toTM2ComputableAux port
  | .seq p q => RoutineComposition.seq (routine library p) (routine library q)
  | .branch b p q => RoutineControl.branch b (routine library p) (routine library q)
  | .loop b p => RoutineControl.loop b (routine library p)

/-- On an ordinary polynomial library the finite code is literally the old
structured compiler's code. Only the execution accounting is stronger. -/
theorem routine_eq_compiler {R : I → List A → List A → Prop}
    (library : ∀ i, FiniteImplementation (R i)) (p : Program K A σ I) :
    routine (fun i => FiniteAux.ofImplementation (library i)) p =
      Compiler.routine (fun i => (library i).toImplementation) p := by
  induction p with
  | atom o => rfl
  | call i port => rfl
  | seq p q hp hq => simp only [routine, Compiler.routine, hp, hq]
  | branch b p q hp hq => simp only [routine, Compiler.routine, hp, hq]
  | loop b p hp => simp only [routine, Compiler.routine, hp]

/-- All private alphabets are inherited from a callee or are finite sums of
such alphabets. No finiteness premise is introduced after compilation. -/
noncomputable def routine_alphabets_finite (library : I → FiniteAux A)
    (p : Program K A σ I) : ∀ w, Fintype ((routine library p).Δ w) := by
  induction p with
  | atom o =>
      change ∀ w : Empty, Fintype A
      intro w
      exact w.elim
  | call i port =>
      change ∀ w : Unit ⊕ (library i).tm.K,
        Fintype (Sum.elim (fun _ : Unit => A) (library i).tm.Γ w)
      intro w
      cases w with
      | inl _ =>
          change Fintype A
          infer_instance
      | inr k => exact (library i).workingAlphabetFinite k
  | seq p q hp hq =>
      change ∀ w : (routine library p).W ⊕ (routine library q).W,
        Fintype (Sum.elim (routine library p).Δ (routine library q).Δ w)
      intro w
      cases w with
      | inl w => exact hp w
      | inr w => exact hq w
  | branch b p q hp hq =>
      change ∀ w : (routine library p).W ⊕ (routine library q).W,
        Fintype (Sum.elim (routine library p).Δ (routine library q).Δ w)
      intro w
      cases w with
      | inl w => exact hp w
      | inr w => exact hq w
  | loop b p hp => exact hp

/-- The existing compiled routine takes at most the sum of the actual
callee/transfer/guard charges along the given execution. -/
theorem correct (library : I → FiniteAux A)
    {p : Program K A σ I} {s t : Store (fun _ : K => A) σ} {charged : ℕ}
    (h : WeightedExecutes library p s t charged) :
    ∃ steps ≤ charged, (routine library p).Executes s t steps := by
  induction h with
  | atom o s => exact ⟨1, le_rfl, Atom.executes o s⟩
  | call i port s answer time run =>
      have hTime := run.steps_le_m
      have hPhysical := Call.executes (library i).toTM2ComputableAux port s answer run.steps
        (Runs.of_iterate run.evals_in_steps)
      exact ⟨callCharge run.steps (s.stk port) answer,
        by unfold callCharge; omega, hPhysical⟩
  | @seq p q s u t a b hp hq ihp ihq =>
      obtain ⟨m, hm, hmp⟩ := ihp
      obtain ⟨n, hn, hnq⟩ := ihq
      exact ⟨m + n, Nat.add_le_add hm hn,
        RoutineComposition.seq_executes _ _ hmp hnq⟩
  | @branch_true p q s t a b hb hp ih =>
      obtain ⟨m, hm, hRun⟩ := ih
      exact ⟨m + 1, Nat.add_le_add_right hm 1,
        RoutineControl.branch_true b _ _ hb hRun⟩
  | @branch_false p q s t a b hb hp ih =>
      obtain ⟨m, hm, hRun⟩ := ih
      exact ⟨m + 1, Nat.add_le_add_right hm 1,
        RoutineControl.branch_false b _ _ hb hRun⟩
  | loop_false hb => exact ⟨1, le_rfl, RoutineControl.loop_false _ _ _ hb⟩
  | @loop_true p s u t a c b hb hp hloop ihp ihloop =>
      obtain ⟨m, hm, hRun⟩ := ihp
      obtain ⟨n, hn, hLoop⟩ := ihloop
      exact ⟨m + n + 1, by omega,
        RoutineControl.loop_true b _ hb hRun hLoop⟩

variable [Fintype K] [Fintype σ]

/-- An actual output witness for the same finite machine, at the exact
input-dependent weighted bound. -/
theorem outputs (library : I → FiniteAux A) (p : Program K A σ I)
    (input output : K) (initial : σ) (xs ys : List A) (charged : ℕ)
    (h : WeightedExecutes library p (ioStore input initial xs)
      (ioStore output initial ys) charged) :
    Nonempty (TM2OutputsInTime
      (RoutineMachine.machine (routine library p) input output initial)
      xs (some ys) charged) := by
  obtain ⟨steps, hSteps, hRun⟩ := correct library h
  obtain ⟨actual⟩ := RoutineMachine.outputs (routine library p) input output initial xs ys steps hRun
  exact ⟨{actual with steps_le_m := actual.steps_le_m.trans hSteps}⟩

/-- Fix the actual finite library and finite program once, then certify the
weighted execution separately for each input. Nothing depends on replacing a
callee's ruler by a polynomial in a larger persistent word's length. -/
noncomputable def compile {α β : Type} (library : I → FiniteAux A)
    (p : Program K A σ I) (input output : K) (initial : σ)
    (encoding : α → List A) (resultEncoding : β → List A) (function : α → β)
    (bound : α → ℕ)
    (hRun : ∀ a, ∃ charged ≤ bound a,
      WeightedExecutes library p (ioStore input initial (encoding a))
        (ioStore output initial (resultEncoding (function a))) charged) :
    FinitePointwiseRuntime.Computer encoding resultEncoding function bound := by
  let r := routine library p
  refine {
    tm := RoutineMachine.machine r input output initial
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    workingAlphabetFinite := ?_
    outputsFun := ?_ }
  · intro k
    change Fintype (Sum.elim (fun _ : K => A) r.Δ k)
    cases k with
    | inl _ =>
        change Fintype A
        infer_instance
    | inr w => exact routine_alphabets_finite library p w
  · intro a
    apply Classical.choice
    obtain ⟨charged, hBound, hTrace⟩ := hRun a
    obtain ⟨actual⟩ := outputs library p input output initial
      (encoding a) (resultEncoding (function a)) charged hTrace
    refine ⟨?_⟩
    change TM2OutputsInTime (RoutineMachine.machine r input output initial)
      ((encoding a).map id) (some ((resultEncoding (function a)).map id)) (bound a)
    rw [List.map_id, List.map_id]
    exact {actual with steps_le_m := actual.steps_le_m.trans hBound}

end Structured

section SourceTransport

variable {K σ I : Type} [DecidableEq K]
  {R : I → List A → List A → Prop} {sizes : I → ℕ}

/-- Reuse an existing source trace when every canonical call has an actual
weighted bound C. The premise is only about the source contract, literal
arguments and actual library machine; it is not an all-word simulation axiom. -/
theorem WeightedExecutes.of_source (library : I → FiniteAux A)
    {p : Program K A σ I} {s t : Store (fun _ : K => A) σ} {n C : ℕ}
    (hC : 1 ≤ C)
    (hCalls : ∀ i source answer, R i source answer →
      source.length ≤ sizes i → answer.length ≤ sizes i →
      ∃ time, Nonempty (TM2OutputsInTime (library i).tm
        (source.map (library i).inputAlphabet.symm)
        (some (answer.map (library i).outputAlphabet.symm)) time) ∧
        callCharge time source answer ≤ C)
    (h : PointwiseCompiler.Executes R sizes p s t n) :
    ∃ charged ≤ n * C, WeightedExecutes library p s t charged := by
  induction h with
  | atom o s => exact ⟨1, by simpa using hC, .atom o s⟩
  | call i port s answer hr hx hy =>
      obtain ⟨time, ⟨actual⟩, hBound⟩ := hCalls i (s.stk port) answer hr hx hy
      exact ⟨callCharge time (s.stk port) answer, by simpa using hBound,
        .call i port s answer time actual⟩
  | @seq p q s u t a b hp hq ihp ihq =>
      obtain ⟨x, hx, hxp⟩ := ihp
      obtain ⟨y, hy, hyq⟩ := ihq
      exact ⟨x + y, by nlinarith, .seq hxp hyq⟩
  | @branch_true p q s t a b hb hp ih =>
      obtain ⟨x, hx, hxp⟩ := ih
      exact ⟨x + 1, by nlinarith, .branch_true hb hxp⟩
  | @branch_false p q s t a b hb hp ih =>
      obtain ⟨x, hx, hxp⟩ := ih
      exact ⟨x + 1, by nlinarith, .branch_false hb hxp⟩
  | loop_false hb => exact ⟨1, by simpa using hC, .loop_false hb⟩
  | @loop_true p s u t a c b hb hp hloop ihp ihloop =>
      obtain ⟨x, hx, hxp⟩ := ihp
      obtain ⟨y, hy, hyq⟩ := ihloop
      exact ⟨x + y + 1, by nlinarith, .loop_true hb hxp hyq⟩

/-- The older common-size source semantics embeds without changing its
trace, and still uses the literal actual call witnesses above. -/
theorem WeightedExecutes.of_uniform_source (library : I → FiniteAux A)
    {p : Program K A σ I} {s t : Store (fun _ : K => A) σ} {n C size : ℕ}
    (hC : 1 ≤ C)
    (hCalls : ∀ i source answer, R i source answer →
      source.length ≤ size → answer.length ≤ size →
      ∃ time, Nonempty (TM2OutputsInTime (library i).tm
        (source.map (library i).inputAlphabet.symm)
        (some (answer.map (library i).outputAlphabet.symm)) time) ∧
        callCharge time source answer ≤ C)
    (h : Lax218471.Programs.Executes R size p s t n) :
    ∃ charged ≤ n * C, WeightedExecutes library p s t charged :=
  WeightedExecutes.of_source library hC hCalls (PointwiseCompiler.Executes.of_uniform h)

end SourceTransport

section QuantitativeComposition

variable {α β γ : Type} [Fintype A] [Inhabited A]
  {ea : α → List A} {eb : β → List A} {ec : γ → List A}
  {f : α → β} {g : β → γ} {firstBound : α → ℕ} {secondBound : β → ℕ}

/-- Literal two-call cost, retaining each machine's own dimensions and
input-length ruler and charging the actual three boundary words. -/
def compositionBound (a : α) : ℕ :=
  callCharge (firstBound a) (ea a) (eb (f a)) +
    callCharge (secondBound (f a)) (eb (f a)) (ec (g (f a)))

/-- Quantitative composition at the actual intermediate input, through the
same two-call physical compiler. No polynomial is evaluated on a queue cap. -/
noncomputable def comp
    (first : FinitePointwiseRuntime.Computer ea eb f firstBound)
    (second : FinitePointwiseRuntime.Computer eb ec g secondBound) :
    FinitePointwiseRuntime.Computer ea ec (g ∘ f)
      (compositionBound (ea := ea) (eb := eb) (ec := ec)
        (f := f) (g := g) (firstBound := firstBound) (secondBound := secondBound)) := by
  let library : Bool → FiniteAux A := fun b =>
    if b then FiniteAux.ofComputer second else FiniteAux.ofComputer first
  let p : Program Unit A Unit Bool := .seq (.call false ()) (.call true ())
  apply compile library p () () () ea ec (g ∘ f) _
  intro a
  have hFirst := WeightedExecutes.call (σ := Unit) (library := library)
    false () (ioStore () () (ea a)) (eb (f a)) (firstBound a)
    (by simpa [library, FiniteAux.ofComputer, ioStore] using first.outputsFun a)
  rw [Combinators.store_replace] at hFirst
  have hSecond := WeightedExecutes.call (σ := Unit) (library := library)
    true () (ioStore () () (eb (f a))) (ec (g (f a))) (secondBound (f a))
    (by simpa [library, FiniteAux.ofComputer, ioStore] using second.outputsFun (f a))
  rw [Combinators.store_replace] at hSecond
  refine ⟨_, le_rfl, ?_⟩
  simpa [p, compositionBound, ioStore, Function.comp_apply] using
    WeightedExecutes.seq hFirst hSecond

/-- A convenient expanded arithmetic form for the final common envelope. -/
theorem compositionBound_eq (a : α) :
    compositionBound (ea := ea) (eb := eb) (ec := ec) (f := f) (g := g)
      (firstBound := firstBound) (secondBound := secondBound) a =
      firstBound a + secondBound (f a) + 2 * (ea a).length +
        4 * (eb (f a)).length + 2 * (ec (g (f a))).length + 8 := by
  unfold compositionBound callCharge
  omega

/-- Substituting a proved literal boundary-length bound changes only the
quantitative theorem, not the composed machine. -/
theorem compositionBound_le (a : α) (L M N : ℕ)
    (hL : (ea a).length ≤ L) (hM : (eb (f a)).length ≤ M)
    (hN : (ec (g (f a))).length ≤ N) :
    compositionBound (ea := ea) (eb := eb) (ec := ec) (f := f) (g := g)
      (firstBound := firstBound) (secondBound := secondBound) a ≤
      firstBound a + secondBound (f a) + 2 * L + 4 * M + 2 * N + 8 := by
  rw [compositionBound_eq]
  omega

end QuantitativeComposition

end FairDivision.Optimization.FiniteWeightedCompiler
