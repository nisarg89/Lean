import ArithmeticPrograms.Machines.FiniteTM2Polytime
import Lax218471Proofs.Embedding
import Lax218471Proofs.Transfer
import Lax218471Proofs.OutputBounds
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# A finite unary-clock wrapper for a fixed TM2 computer

The wrapper has a fresh public input and output stack. Its input alphabet is
`Bool ⊕ A`: `inl false` is one clock tick, `inl true` ends the clock, and
`inr a` is an original input symbol. No source instruction runs before the
entire payload has been copied into the source input stack in its original
order. One tick guards one complete source transition.

A successful source halt copies its output to the public output stack.
Timeouts and malformed frames return an empty public output. Every exit
clears all private stacks and resets finite control, including a timeout
that interrupts a source machine with nonempty private stacks. Thus the
wrapper targets Mathlib's exact `haltList` convention.

 The clock is supplied as explicit
unary input here; the polynomial clock producer is a separate fixed machine.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.ClockedTM2

open Turing Lax218471Proofs
open Lax218471Proofs.OutputBounds
open FairDivision.Optimization.FiniteTM2

inductive Aux
  | input | clock | reverseInput | reverseOutput | output
  deriving DecidableEq, Fintype

structure Scratch (A B : Type) where
  inputHead : Option (Bool ⊕ A) := none
  aHead : Option A := none
  bHead : Option B := none
  found : Bool := false
  deriving Fintype

inductive Label (Λ : Type) (N : ℕ)
  | header | payload | restoreInput | source (l : Λ)
  | reverseOutput | restoreOutput | clear (i : Fin (N + 1))
  deriving Fintype

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]
  [Inhabited A] [Inhabited B]
  (computer : TM2ComputableAux A B)

local instance sourceStackFinite : Fintype computer.tm.K := computer.tm.kFin
local instance sourceLabelFinite : Fintype computer.tm.Λ := computer.tm.ΛFin
local instance sourceControlFinite : Fintype computer.tm.σ := computer.tm.σFin

abbrev Stack := computer.tm.K ⊕ Aux

abbrev Alphabet : Stack computer → Type :=
  Sum.elim computer.tm.Γ (fun
    | .input => Bool ⊕ A
    | .clock => Unit
    | .reverseInput => A
    | .reverseOutput => B
    | .output => B)

local instance auxAlphabetFinite (k : Aux) :
    Fintype (Alphabet computer (.inr k)) := by
  cases k <;> dsimp [Alphabet] <;> infer_instance

local instance auxAlphabetInhabited (k : Aux) :
    Inhabited (Alphabet computer (.inr k)) := by
  cases k <;> dsimp [Alphabet] <;> infer_instance

abbrev Control := computer.tm.σ × Scratch A B
abbrev Labels := Label computer.tm.Λ (Fintype.card (Stack computer))
abbrev Cfg := TM2.Cfg (Alphabet computer) (Labels computer) (Control computer)

/-- The source stacks and source finite control are retained literally. -/
def embedding : Embedding computer.tm.Γ (Alphabet computer)
    computer.tm.σ (Control computer) (Scratch A B) where
  stack := ⟨Sum.inl, Sum.inl_injective⟩
  symbol _ := Equiv.refl _
  state := Equiv.refl _

abbrev ARegisterFrame := computer.tm.σ × Option (Bool ⊕ A) × Option B × Bool
abbrev BRegisterFrame := computer.tm.σ × Option (Bool ⊕ A) × Option A × Bool

/-- Reuse the existing proved one-stack transfer program. -/
def registerA : Control computer ≃ ARegisterFrame computer × Option A where
  toFun s := ((s.1, s.2.inputHead, s.2.bHead, s.2.found), s.2.aHead)
  invFun s := (s.1.1, {
    inputHead := s.1.2.1
    aHead := s.2
    bHead := s.1.2.2.1
    found := s.1.2.2.2 })
  left_inv := by rintro ⟨s, h, a, b, f⟩; rfl
  right_inv := by rintro ⟨⟨s, h, b, f⟩, a⟩; rfl

def registerB : Control computer ≃ BRegisterFrame computer × Option B where
  toFun s := ((s.1, s.2.inputHead, s.2.aHead, s.2.found), s.2.bHead)
  invFun s := (s.1.1, {
    inputHead := s.1.2.1
    aHead := s.1.2.2.1
    bHead := s.2
    found := s.1.2.2.2 })
  left_inv := by rintro ⟨s, h, a, b, f⟩; rfl
  right_inv := by rintro ⟨⟨s, h, a, f⟩, b⟩; rfl

def initialControl : Control computer := (computer.tm.initialState, {})

def cleanupStart : Labels computer := .clear ⟨0, by omega⟩

def cleanupNext (i : Fin (Fintype.card (Stack computer) + 1))
    (hi : i.val < Fintype.card (Stack computer)) : Labels computer :=
  .clear ⟨i.val + 1, by omega⟩

def code : Labels computer →
    TM2.Stmt (Alphabet computer) (Labels computer) (Control computer)
  | .header =>
      .pop (.inr .input)
        (fun s h => (s.1, {s.2 with inputHead := h}))
        (.branch (fun s => match s.2.inputHead with
            | some (.inl false) => true | _ => false)
          (.push (.inr .clock) (fun _ => ()) (.goto (fun _ => .header)))
          (.branch (fun s => match s.2.inputHead with
              | some (.inl true) => true | _ => false)
            (.goto (fun _ => .payload))
            (.goto (fun _ => cleanupStart computer))))
  | .payload =>
      .pop (.inr .input)
        (fun s h => (s.1, {s.2 with inputHead := h}))
        (.branch (fun s => s.2.inputHead.isNone)
          (.goto (fun _ => .restoreInput))
          (.branch (fun s => match s.2.inputHead with
              | some (.inr _) => true | _ => false)
            (.push (.inr .reverseInput)
              (fun s => match s.2.inputHead with
                | some (.inr a) => a | _ => default)
              (.goto (fun _ => .payload)))
            (.goto (fun _ => cleanupStart computer))))
  | .restoreInput =>
      Transfer.stmt (registerA computer) (.inr .reverseInput)
        (.inl computer.tm.k₀) id computer.inputAlphabet.symm
        .restoreInput (some (.source computer.tm.main))
  | .source l =>
      .pop (.inr .clock)
        (fun s h => (s.1, {s.2 with found := h.isSome}))
        (.branch (fun s => s.2.found)
          ((embedding computer).stmt Label.source
            (some .reverseOutput) (computer.tm.m l))
          (.goto (fun _ => cleanupStart computer)))
  | .reverseOutput =>
      Transfer.stmt (registerB computer) (.inl computer.tm.k₁)
        (.inr .reverseOutput) computer.outputAlphabet id
        .reverseOutput (some .restoreOutput)
  | .restoreOutput =>
      Transfer.stmt (registerB computer) (.inr .reverseOutput)
        (.inr .output) id id .restoreOutput
        (some (cleanupStart computer))
  | .clear i =>
      if hi : i.val < Fintype.card (Stack computer) then
        let k := (Fintype.equivFin (Stack computer)).symm ⟨i.val, hi⟩
        if k = .inr .output then
          .goto (fun _ => cleanupNext computer i hi)
        else
          .pop k (fun s h => (s.1, {s.2 with found := h.isSome}))
            (.branch (fun s => s.2.found)
              (.goto (fun _ => .clear i))
              (.goto (fun _ => cleanupNext computer i hi)))
      else
        .load (fun _ => initialControl computer) .halt

/-- The machine has no infinite alphabets introduced by the wrapper. -/
def machine : FinTM2 where
  K := Stack computer
  k₀ := .inr .input
  k₁ := .inr .output
  Γ := Alphabet computer
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ A))
  Λ := Labels computer
  main := .header
  σ := Control computer
  initialState := initialControl computer
  m := code computer

def alphabetFinite (h : ∀ k, Fintype (computer.tm.Γ k)) :
    ∀ k, Fintype ((machine computer).Γ k) := by
  intro k
  change Fintype (Alphabet computer k)
  cases k with
  | inl k => exact h k
  | inr k => exact auxAlphabetFinite computer k

/-- Explicit frame accepted by the wrapper. -/
def frame (ticks : ℕ) (input : List A) : List (Bool ⊕ A) :=
  List.replicate ticks (.inl false) ++ .inl true :: input.map Sum.inr

def decodePayload : List (Bool ⊕ A) → Option (List A)
  | [] => some []
  | .inl _ :: _ => none
  | .inr a :: rest => (decodePayload rest).map (a :: ·)

def parseAux : ℕ → List (Bool ⊕ A) → Option (ℕ × List A)
  | _, [] => none
  | ticks, .inl false :: rest => parseAux (ticks + 1) rest
  | ticks, .inl true :: rest => (decodePayload rest).map (ticks, ·)
  | _, .inr _ :: _ => none

def parse (word : List (Bool ⊕ A)) : Option (ℕ × List A) :=
  parseAux 0 word

@[simp] theorem decodePayload_map (word : List A) :
    decodePayload (word.map Sum.inr) = some word := by
  induction word with
  | nil => rfl
  | cons a rest ih => simp [decodePayload, ih]

private theorem parseAux_frame (before ticks : ℕ) (word : List A) :
    parseAux before (frame ticks word) = some (before + ticks, word) := by
  induction ticks generalizing before with
  | zero => simp [frame, parseAux]
  | succ ticks ih =>
      simpa [frame, List.replicate_succ, parseAux, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ih (before + 1)

@[simp] theorem parse_frame (ticks : ℕ) (word : List A) :
    parse (frame ticks word) = some (ticks, word) := by
  simpa [parse] using parseAux_frame 0 ticks word

private theorem parseAux_size {word : List (Bool ⊕ A)}
    {before ticks : ℕ} {payload : List A}
    (h : parseAux before word = some (ticks, payload)) :
    before ≤ ticks ∧ ticks - before + payload.length + 1 ≤ word.length := by
  induction word generalizing before with
  | nil => simp [parseAux] at h
  | cons symbol rest ih =>
      cases symbol with
      | inl b =>
          cases b with
          | false =>
              obtain ⟨hbefore, hlength⟩ := ih h
              simp only [List.length_cons]
              omega
          | true =>
              simp only [parseAux, Option.map_eq_some_iff] at h
              obtain ⟨p, hp, heq⟩ := h
              have hlen : p.length ≤ rest.length := by
                clear ih heq
                induction rest generalizing p with
                | nil => simp [decodePayload] at hp; cases hp; exact le_rfl
                | cons a rest ihr =>
                    cases a with
                    | inl a => simp [decodePayload] at hp
                    | inr a =>
                        simp only [decodePayload, Option.map_eq_some_iff] at hp
                        obtain ⟨q, hq, heq⟩ := hp
                        have hpq : p = a :: q := heq.symm
                        rw [hpq]
                        exact Nat.succ_le_succ (ihr q hq)
              have ht : before = ticks := congrArg Prod.fst heq
              have hpayload : p = payload := congrArg Prod.snd heq
              rw [← ht, ← hpayload]
              simp only [List.length_cons]
              omega
      | inr a => simp [parseAux] at h

theorem parse_size {word : List (Bool ⊕ A)} {ticks : ℕ} {payload : List A}
    (h : parse word = some (ticks, payload)) :
    ticks + payload.length + 1 ≤ word.length := by
  simpa [parse] using (parseAux_size h).2

/-- A bounded source run stops at the first source halt, or after its final
available transition. This is a word function, not a new machine model. -/
def bounded : ℕ → computer.tm.Cfg → computer.tm.Cfg
  | 0, c => c
  | ticks + 1, c =>
      match c.l with
      | none => c
      | some l => bounded ticks (TM2.stepAux (computer.tm.m l) c.var c.stk)

def usedTicks : ℕ → computer.tm.Cfg → ℕ
  | 0, _ => 0
  | ticks + 1, c =>
      match c.l with
      | none => 0
      | some l => usedTicks ticks (TM2.stepAux (computer.tm.m l) c.var c.stk) + 1

private theorem source_step_of_label {c : computer.tm.Cfg} {l : computer.tm.Λ}
    (hl : c.l = some l) :
    computer.tm.step c = some (TM2.stepAux (computer.tm.m l) c.var c.stk) := by
  cases c with
  | mk label state data => cases hl; rfl

private theorem source_step_none {c : computer.tm.Cfg} (hl : c.l = none) :
    computer.tm.step c = none := by
  cases c with
  | mk label state data => cases hl; rfl

theorem bounded_run (ticks : ℕ) (c : computer.tm.Cfg) :
    usedTicks computer ticks c ≤ ticks ∧
    Runs computer.tm.step c (bounded computer ticks c)
      (usedTicks computer ticks c) ∧
    ((bounded computer ticks c).l = none ∨
      usedTicks computer ticks c = ticks) := by
  induction ticks generalizing c with
  | zero => exact ⟨le_rfl, .refl _, Or.inr rfl⟩
  | succ ticks ih =>
      cases hl : c.l with
      | none =>
          simp only [usedTicks, bounded, hl]
          exact ⟨Nat.zero_le _, .refl _, Or.inl (by trivial)⟩
      | some l =>
          obtain ⟨ht, hr, hh⟩ := ih
            (TM2.stepAux (computer.tm.m l) c.var c.stk)
          refine ⟨by simpa [usedTicks, hl] using Nat.succ_le_succ ht,
            ?_, ?_⟩
          · simpa [usedTicks, bounded, hl] using
              Runs.cons (show computer.tm.step c =
                some (TM2.stepAux (computer.tm.m l) c.var c.stk) by
                  exact source_step_of_label computer hl) hr
          · simpa [usedTicks, bounded, hl] using
              hh

/-- More available ticks do not change a source run after it has halted. -/
theorem bounded_of_run {c z : computer.tm.Cfg} {steps ticks : ℕ}
    (hrun : Runs computer.tm.step c z steps) (hhalt : z.l = none)
    (henough : steps ≤ ticks) : bounded computer ticks c = z := by
  induction hrun generalizing ticks with
  | refl =>
      induction ticks with
      | zero => rfl
      | succ ticks ih => simpa [bounded, hhalt]
  | @cons c u z steps hstep hrest ih =>
      cases ticks with
      | zero => omega
      | succ ticks =>
          cases hl : c.l with
          | none =>
              rw [source_step_none computer hl] at hstep
              contradiction
          | some l =>
              have hu : TM2.stepAux (computer.tm.m l) c.var c.stk = u := by
                rw [source_step_of_label computer hl] at hstep
                exact Option.some.inj hstep
              simpa [bounded, hl, hu] using ih hhalt (by omega)

/-- Word semantics of the clock wrapper, including malformed frames. -/
def result (word : List (Bool ⊕ A)) : List B :=
  match parse word with
  | none => []
  | some (ticks, payload) =>
      let c := bounded computer ticks
        (initList computer.tm (payload.map computer.inputAlphabet.symm))
      if c.l.isNone then (c.stk computer.tm.k₁).map computer.outputAlphabet else []

/-- On a frame with enough ticks, the wrapper's word result is exactly the
source result. This theorem uses only source behavior on this one input. -/
theorem result_of_outputs (ticks : ℕ) (input : List A) (output : List B)
    (h : TM2OutputsInTime computer.tm
      (input.map computer.inputAlphabet.symm)
      (some (output.map computer.outputAlphabet.symm)) ticks) :
    result computer (frame ticks input) = output := by
  have hr := Runs.of_iterate h.evals_in_steps
  have hb := bounded_of_run computer hr
    (show (haltList computer.tm
      (output.map computer.outputAlphabet.symm)).l = none from rfl)
    h.steps_le_m
  simp only [result, parse_frame, hb, haltList, Option.isNone_none, ite_true]
  simp

/-- Per-transition source stack growth, reused from the existing TM2
output-size proof rather than re-proved for the clock wrapper. -/
def pushMass : ℕ := ∑ k : computer.tm.K,
  machinePushBudget computer.tm k

def sourceMass (c : computer.tm.Cfg) : ℕ :=
  ∑ k : computer.tm.K, (c.stk k).length

theorem sourceMass_run {c z : computer.tm.Cfg} {steps : ℕ}
    (h : Runs computer.tm.step c z steps) :
    sourceMass computer z ≤ sourceMass computer c +
      steps * pushMass computer := by
  have hs := fun k => Lax218471Proofs.OutputBounds.run_length
    computer.tm h k
  calc
    sourceMass computer z ≤
        ∑ k : computer.tm.K,
          ((c.stk k).length + steps * machinePushBudget computer.tm k) :=
      Finset.sum_le_sum (fun k _ => hs k)
    _ = sourceMass computer c + steps * pushMass computer := by
      simp [sourceMass, pushMass, Finset.sum_add_distrib, Finset.mul_sum]

end

end FairDivision.Optimization.ClockedTM2
