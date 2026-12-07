import ArithmeticPrograms.Machines.FiniteTM2Polytime
import Lax218471Proofs.Transfer
import Mathlib.Tactic

/-!
# Finite-state word transducers as actual polynomial TM2 computers

A fixed finite control consumes one input symbol per transition and emits at
most a fixed number of output symbols, followed by a bounded final suffix.
The bounded emission is literal finite statement syntax; no list-valued
infinite register is introduced. A second stack restores the output order.
This supplies the small Boolean/symbol codecs used around FE's actual machines.

-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FairDivision.Optimization.FiniteWordTransducerTM2

open Turing Lax218471Proofs Polynomial
open FairDivision.Optimization.FiniteTM2

inductive Port | input | reversed | output
  deriving DecidableEq, Fintype
inductive Label | scan | restore | finish
  deriving DecidableEq, Fintype

variable {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
  [Inhabited A] [Inhabited B]

structure Transducer (S A B : Type) where
  initial : S
  step : S → A → S × List B
  finish : S → List B
  slots : ℕ

namespace Transducer

variable (T : Transducer S A B)

abbrev Alphabet : Port → Type
  | .input => A
  | .reversed => B
  | .output => B
abbrev Control := (S × Option A) × Option B
abbrev Cfg := TM2.Cfg (Alphabet (A := A) (B := B)) Label (Control (S := S) (A := A) (B := B))

def initialControl : Control (S := S) (A := A) (B := B) := ((T.initial, none), none)

/-- A fixed number of syntactic output slots; all lists are computed from
finite control, never stored as a list-valued machine register. -/
def emitSlots : ℕ →
    (Control (S := S) (A := A) (B := B) → List B) →
    TM2.Stmt (Alphabet (A := A) (B := B)) Label
      (Control (S := S) (A := A) (B := B)) →
    TM2.Stmt (Alphabet (A := A) (B := B)) Label
      (Control (S := S) (A := A) (B := B))
  | 0, _, next => next
  | n + 1, out, next =>
      .branch (fun s => (out s).isEmpty)
        (emitSlots n (fun s => (out s).tail) next)
        (.push .reversed (fun s => (out s).headD default)
          (emitSlots n (fun s => (out s).tail) next))

def code : Label → TM2.Stmt (Alphabet (A := A) (B := B)) Label
    (Control (S := S) (A := A) (B := B))
  | .scan => .pop .input (fun s h => ((s.1.1, h), s.2))
      (.branch (fun s => s.1.2.isSome)
        (emitSlots T.slots (fun s => (T.step s.1.1 (s.1.2.getD default)).2)
          (.load (fun s => (((T.step s.1.1 (s.1.2.getD default)).1, s.1.2), s.2))
            (.goto (fun _ => .scan))))
        (emitSlots T.slots (fun s => T.finish s.1.1)
          (.goto (fun _ => .restore))))
  | .restore => Transfer.stmt (Equiv.refl _)
      .reversed .output id id .restore (some .finish)
  | .finish => .load (fun _ => T.initialControl) .halt

def machine : FinTM2 where
  K := Port
  k₀ := .input
  k₁ := .output
  Γ := Alphabet (A := A) (B := B)
  Λ := Label
  main := .scan
  σ := Control (S := S) (A := A) (B := B)
  initialState := T.initialControl
  m := T.code

def outputFrom : S → List A → List B
  | s, [] => (T.finish s).take T.slots
  | s, a :: rest =>
      let next := T.step s a
      next.2.take T.slots ++ outputFrom next.1 rest

def output (word : List A) : List B := T.outputFrom T.initial word

def «stacks» (input : List A) (reversed output : List B) :
    ∀ k : Port, List (Alphabet (A := A) (B := B) k)
  | .input => input
  | .reversed => reversed
  | .output => output

def cfg (label : Label) (s : S) (head : Option A) (scratch : Option B)
    (input : List A) (reversed output : List B) : Cfg (S := S) (A := A) (B := B) :=
  ⟨some label, ((s, head), scratch), «stacks» input reversed output⟩

private theorem emitSlots_stepAux
    (n : ℕ) (out : Control (S := S) (A := A) (B := B) → List B)
    (next : TM2.Stmt (Alphabet (A := A) (B := B)) Label
      (Control (S := S) (A := A) (B := B)))
    (v : Control (S := S) (A := A) (B := B))
    (data : ∀ k, List (Alphabet (A := A) (B := B) k)) :
    TM2.stepAux (emitSlots n out next) v data =
      TM2.stepAux next v
        (Function.update data .reversed
          (((out v).take n).reverse ++ data .reversed)) := by
  induction n generalizing out data with
  | zero => simp [emitSlots]
  | succ n ih =>
      cases hout : out v with
      | nil =>
          simp [emitSlots, TM2.stepAux, hout, ih]
      | cons b rest =>
          simp [emitSlots, TM2.stepAux, hout, ih, List.take_succ_cons,
            List.reverse_cons, List.append_assoc, Function.update_idem]

/-- The complete scan emits the specified bounded blocks in reverse order. -/
theorem scan_run (word : List A) (s : S) (head : Option A)
    (scratch : Option B) (reversed output : List B) :
    ∃ final : S,
      Runs T.machine.step
        (cfg .scan s head scratch word reversed output)
        (cfg .restore final none scratch []
          ((T.outputFrom s word).reverse ++ reversed) output)
        (word.length + 1) := by
  induction word generalizing s head reversed with
  | nil =>
      refine ⟨s, Runs.one ?_⟩
      simp [FinTM2.step, machine, TM2.step, TM2.stepAux, code,
        emitSlots_stepAux, cfg, «stacks», outputFrom]
      funext k
      cases k <;> simp [«stacks»]
  | cons a rest ih =>
      let next := T.step s a
      let emitted := next.2.take T.slots
      have hstep : T.machine.step
          (cfg .scan s head scratch (a :: rest) reversed output) =
          some (cfg .scan next.1 (some a) scratch rest
            (emitted.reverse ++ reversed) output) := by
        simp [FinTM2.step, machine, TM2.step, TM2.stepAux, code,
          emitSlots_stepAux, cfg, «stacks», next, emitted]
        funext k
        cases k <;> simp [«stacks»]
      obtain ⟨final, hrest⟩ := ih next.1 (some a) (emitted.reverse ++ reversed)
      refine ⟨final, ?_⟩
      simpa [outputFrom, next, emitted, List.reverse_append,
        List.append_assoc, Nat.add_comm] using Runs.cons hstep hrest

theorem outputFrom_length (s : S) (word : List A) :
    (T.outputFrom s word).length ≤ (word.length + 1) * T.slots := by
  induction word generalizing s with
  | nil => simpa [outputFrom] using List.length_take_le T.slots (T.finish s)
  | cons a rest ih =>
      have ht := List.length_take_le T.slots (T.step s a).2
      have hr := ih (T.step s a).1
      simp only [outputFrom, List.length_append, List.length_cons]
      nlinarith

def time : Polynomial ℕ := C (T.slots + 1) * X + C (T.slots + 3)

/-- One fixed machine on every input, with an explicit linear time bound. -/
theorem run (word : List A) :
    ∃ steps ≤ T.time.eval word.length,
      Runs T.machine.step (initList T.machine word)
        (haltList T.machine (T.output word)) steps := by
  obtain ⟨final, hscan⟩ := T.scan_run word T.initial none none [] []
  have hcopy := Transfer.runs
    (Equiv.refl (Control (S := S) (A := A) (B := B)))
    Port.reversed Port.output (by decide)
    id id Label.restore (some Label.finish) T.code rfl
    («stacks» (A := A) (B := B) [] [] []) (final, none) none
    (T.output word).reverse []
  have hstart : Transfer.cfg
      (Equiv.refl (Control (S := S) (A := A) (B := B)))
      Port.reversed Port.output («stacks» (A := A) (B := B) [] [] [])
      (some Label.restore) (final, none) none (T.output word).reverse [] =
      cfg .restore final none none [] (T.output word).reverse [] := by
    apply RoutineComposition.cfg_ext <;> simp [Transfer.cfg, Transfer.data, cfg, «stacks»]
    funext k
    cases k <;> simp [«stacks»]
  have hend : Transfer.cfg
      (Equiv.refl (Control (S := S) (A := A) (B := B)))
      Port.reversed Port.output («stacks» (A := A) (B := B) [] [] [])
      (some Label.finish) (final, none) none []
      (((T.output word).reverse.map (id ∘ id)).reverse ++ []) =
      cfg .finish final none none [] [] (T.output word) := by
    apply RoutineComposition.cfg_ext <;> simp [Transfer.cfg, Transfer.data, cfg, «stacks»]
    funext k
    cases k <;> simp [«stacks»]
  rw [hstart, hend] at hcopy
  have hlast : T.machine.step (cfg .finish final none none [] [] (T.output word)) =
      some (haltList T.machine (T.output word)) := by
    simp [FinTM2.step, machine, TM2.step, TM2.stepAux, code,
      cfg, «stacks», initialControl, haltList]
    funext k
    cases k <;> simp [«stacks»]
  have hlength := T.outputFrom_length T.initial word
  have hscan' : Runs (TM2.step T.code)
      (cfg .scan T.initial none none word [] [])
      (cfg .restore final none none [] (T.output word).reverse [])
      (word.length + 1) := by
    dsimp only [FinTM2.Cfg, FinTM2.step, machine] at hscan ⊢
    simpa only [output, List.append_nil] using hscan
  have hinit : initList T.machine word =
      cfg .scan T.initial none none word [] [] := by
    apply RoutineComposition.cfg_ext <;>
      simp [initList, machine, initialControl, cfg, «stacks»]
    funext k
    cases k <;> simp [«stacks»]
  refine ⟨word.length + 1 + ((T.output word).length + 1) + 1, ?_, ?_⟩
  · simp [time, output] at *
    nlinarith
  · rw [hinit]
    dsimp only [FinTM2.Cfg, FinTM2.step, machine]
    simpa only [machine, List.length_reverse, Nat.add_assoc] using
      hscan'.trans (hcopy.trans (Runs.one hlast))

theorem finitePolytime :
    FinitePolytime (id : List A → List A) (id : List B → List B) T.output := by
  refine ⟨{
    tm := T.machine
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T.time
    outputsFun := ?_
    workingAlphabetFinite := fun k => by
      change Fintype (Alphabet (A := A) (B := B) k)
      cases k <;> dsimp [Alphabet] <;> infer_instance }⟩
  intro word
  apply Classical.choice
  obtain ⟨steps, hsteps, hrun⟩ := T.run word
  refine ⟨⟨⟨steps, ?_⟩, hsteps⟩⟩
  have mapInvRefl {X : Type} (xs : List X) :
      xs.map (Equiv.refl X).invFun = xs := by
    change xs.map id = xs
    exact List.map_id xs
  change (flip bind T.machine.step)^[steps]
      (some (initList T.machine (word.map (Equiv.refl A).invFun))) =
    some (haltList T.machine ((T.output word).map (Equiv.refl B).invFun))
  rw [mapInvRefl, mapInvRefl]
  exact hrun.iterate

end Transducer

end FairDivision.Optimization.FiniteWordTransducerTM2
