import ArithmeticPrograms.Machines.ClockedTM2AllWords
import Lax759944Proofs.RamToTM.UnaryPowerMacro
import Lax218471Proofs.Transfer

/-!
# A polynomial unary clock producer from the existing unary power macro

Scan the original finite-alphabet input once, retain it in reverse, and place
its length plus one on the unary multiplier stack. The existing proved unary
power program computes `coeffSum p * (length + 1)^degree p`. Copy the payload
back, prepend the delimiter, prepend that many clock ticks, and clear the
multiplier. This produces the exact input frame of `ClockedTM2` on every word.

The polynomial evaluation proof and its exact runtime polynomial are reused
from the pinned Lax unary power development.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.PolynomialClockTM2

open Turing Lax218471Proofs Polynomial
open Lax759944Proofs.RamToTM
open FairDivision.Optimization.FiniteTM2

inductive Aux | input | reversed | output
  deriving DecidableEq, Fintype

inductive Label (d : ℕ)
  | seed | scan | power (l : UnaryPowerLabel d)
  | copyPayload | delimiter | emitClock | clearMultiplier
  deriving Fintype

noncomputable section

variable (A : Type) [Fintype A] [Inhabited A] (p : Polynomial ℕ)

abbrev Stack := UnaryMulStack ⊕ Aux
abbrev Alphabet : Stack → Type :=
  Sum.elim (fun _ => SparseSymbol) (fun
    | .input => A
    | .reversed => A
    | .output => Bool ⊕ A)
abbrev Control := SymbolMoveControl × Option A
abbrev Labels := Label p.natDegree
abbrev Cfg := TM2.Cfg (Alphabet A) (Labels p) (Control A)

def initialControl : Control A := (default, none)

def powerEmbedding : Embedding (fun _ : UnaryMulStack => SparseSymbol)
    (Alphabet A) SymbolMoveControl (Control A) (Option A) where
  stack := ⟨Sum.inl, Sum.inl_injective⟩
  symbol _ := Equiv.refl _
  state := Equiv.refl _

def sparseRegister : Control A ≃ Option A × Option SparseSymbol where
  toFun s := (s.2, s.1.held)
  invFun s := (⟨s.2⟩, s.1)
  left_inv := by rintro ⟨⟨h⟩, a⟩; rfl
  right_inv := by rintro ⟨a, h⟩; rfl

def seedConstants : ℕ →
    TM2.Stmt (Alphabet A) (Labels p) (Control A) →
    TM2.Stmt (Alphabet A) (Labels p) (Control A)
  | 0, next => next
  | n + 1, next => .push (.inl .source) (fun _ => .wordEnd)
      (seedConstants n next)

def code : Labels p → TM2.Stmt (Alphabet A) (Labels p) (Control A)
  | .seed => seedConstants A p (polyCoeffSum p)
      (.push (.inl .multiplier) (fun _ => .wordEnd)
        (.load (fun _ => initialControl A) (.goto (fun _ => .scan))))
  | .scan => .pop (.inr .input) (fun s h => (s.1, h))
      (.branch (fun s => s.2.isSome)
        (.push (.inr .reversed) (fun s => s.2.getD default)
          (.push (.inl .multiplier) (fun _ => .wordEnd)
            (.goto (fun _ => .scan))))
        (.goto (fun _ => .power (unaryPowerStart p.natDegree))))
  | .power l => (powerEmbedding A).stmt Label.power
      (some .copyPayload) (unaryPowerProgram p.natDegree l)
  | .copyPayload => Transfer.stmt (Equiv.refl (Control A))
      (.inr .reversed) (.inr .output) id Sum.inr
      .copyPayload (some .delimiter)
  | .delimiter => .push (.inr .output) (fun _ => .inl true)
      (.goto (fun _ => .emitClock))
  | .emitClock => Transfer.stmt (sparseRegister A)
      (.inl .source) (.inr .output) id (fun _ => .inl false)
      .emitClock (some .clearMultiplier)
  | .clearMultiplier => .pop (.inl .multiplier) (fun s h => (⟨h⟩, s.2))
      (.branch (fun s => s.1.held.isSome)
        (.goto (fun _ => .clearMultiplier))
        (.load (fun _ => initialControl A) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .inr .input
  k₁ := .inr .output
  Γ := Alphabet A
  Γk₀Fin := inferInstanceAs (Fintype A)
  Λ := Labels p
  main := .seed
  σ := Control A
  initialState := initialControl A
  m := code A p

def alphabetFinite : ∀ k, Fintype ((machine A p).Γ k) := by
  intro k
  change Fintype (Alphabet A k)
  cases k with
  | inl k => exact inferInstanceAs (Fintype SparseSymbol)
  | inr k =>
      cases k with
      | input => exact inferInstanceAs (Fintype A)
      | reversed => exact inferInstanceAs (Fintype A)
      | output => exact inferInstanceAs (Fintype (Bool ⊕ A))

def data (input reversed : List A) (accumulator multiplier : ℕ)
    (output : List (Bool ⊕ A)) : ∀ k, List (Alphabet A k)
  | .inl .source => unaryMarkers accumulator
  | .inl .multiplier => unaryMarkers multiplier
  | .inl .destination => []
  | .inl .backup => []
  | .inr .input => input
  | .inr .reversed => reversed
  | .inr .output => output

def boundary (label : Labels p) (head : Option A)
    (input reversed : List A) (accumulator multiplier : ℕ)
    (output : List (Bool ⊕ A)) : Cfg A p :=
  ⟨some label, (default, head), data A input reversed accumulator multiplier output⟩

def result (word : List A) : List (Bool ⊕ A) :=
  ClockedTM2.frame ((polynomialSimpleMajorant p).eval word.length) word

def time : Polynomial ℕ :=
  simpleMajorantEvalCostPolynomial p + polynomialSimpleMajorant p + C 3 * X + C 8

private theorem seed_stepAux (n : ℕ)
    (next : TM2.Stmt (Alphabet A) (Labels p) (Control A))
    (v : Control A) (s : ∀ k, List (Alphabet A k)) :
    TM2.stepAux (seedConstants A p n next) v s =
      TM2.stepAux next v
        (Function.update s (Sum.inl UnaryMulStack.source : Stack)
          (unaryMarkers n ++
            (show List SparseSymbol from s (Sum.inl UnaryMulStack.source)))) := by
  induction n generalizing s with
  | zero => simp [seedConstants, unaryMarkers]
  | succ n ih =>
      simp only [seedConstants, TM2.stepAux]
      rw [ih]
      simp only [unaryMarkers, Function.update_self, Function.update_idem,
        List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem seed_run (word : List A) :
    Runs (machine A p).step (initList (machine A p) word)
      (boundary A p .scan none word [] (polyCoeffSum p) 1 []) 1 := by
  apply Runs.one
  simp [FinTM2.step, machine, TM2.step, code, seed_stepAux, TM2.stepAux,
    initList, boundary, initialControl, data, unaryMarkers]
  funext k
  cases k with
  | inl k => cases k <;> simp [data, unaryMarkers]
  | inr k => cases k <;> simp [data, unaryMarkers]

/-- One input scan both preserves the payload and counts its length in unary. -/
theorem scan_run (word reversed : List A) (accumulator multiplier : ℕ)
    (head : Option A) (output : List (Bool ⊕ A)) :
    Runs (machine A p).step
      (boundary A p .scan head word reversed accumulator multiplier output)
      (boundary A p (.power (unaryPowerStart p.natDegree)) none []
        (word.reverse ++ reversed) accumulator (multiplier + word.length) output)
      (word.length + 1) := by
  induction word generalizing reversed multiplier head with
  | nil =>
      apply Runs.one
      simp [FinTM2.step, machine, TM2.step, TM2.stepAux, code, boundary, data]
  | cons a rest ih =>
      have hstep : (machine A p).step
          (boundary A p .scan head (a :: rest) reversed accumulator multiplier output) =
          some (boundary A p .scan (some a) rest (a :: reversed)
            accumulator (multiplier + 1) output) := by
        simp [FinTM2.step, machine, TM2.step, TM2.stepAux,
          code, boundary, data, unaryMarkers, List.replicate_succ]
        funext k
        cases k with
        | inl k => cases k <;> simp [data, unaryMarkers, List.replicate_succ]
        | inr k => cases k <;> simp [data]
      have hrest := ih (a :: reversed) (multiplier + 1) (some a)
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using Runs.cons hstep hrest

/-- Reuse the exact upstream unary majorant computation on the private stacks. -/
theorem power_run (word : List A) :
    Runs (machine A p).step
      (boundary A p (.power (unaryPowerStart p.natDegree)) none []
        word.reverse (polyCoeffSum p) (word.length + 1) [])
      (boundary A p .copyPayload none [] word.reverse
        ((polynomialSimpleMajorant p).eval word.length) (word.length + 1) [])
      ((simpleMajorantEvalCostPolynomial p).eval word.length + 1) := by
  let base := data A [] word.reverse 0 0 []
  have hsource := Runs.of_iterate (unaryPower_simpleMajorant_correct p word.length)
  have hrun := (powerEmbedding A).runs Label.power (some .copyPayload)
    none base (unaryPowerProgram p.natDegree) (code A p) (fun _ => rfl) hsource
  have hstart : (powerEmbedding A).cfg Label.power (some .copyPayload)
      none base (unaryPowerCfg (unaryPowerStart p.natDegree)
        (unaryMarkers (polyCoeffSum p)) (unaryMarkers (word.length + 1)) [] []) =
      boundary A p (.power (unaryPowerStart p.natDegree)) none [] word.reverse
        (polyCoeffSum p) (word.length + 1) [] := by
    apply Lax218471Proofs.RoutineComposition.cfg_ext
    · rfl
    · rfl
    · apply (powerEmbedding A).liftStacks_eq
      · intro k
        cases k <;>
          simp [boundary, data, powerEmbedding, unaryPowerCfg, unaryMulStacks]
      · intro k hk
        cases k with
        | inl k => exact False.elim (hk k rfl)
        | inr k => cases k <;> rfl
  have hend : (powerEmbedding A).cfg Label.power (some .copyPayload)
      none base (unaryPowerCfg (unaryPowerFinish p.natDegree)
        (unaryMarkers ((polynomialSimpleMajorant p).eval word.length))
        (unaryMarkers (word.length + 1)) [] []) =
      boundary A p (.power (unaryPowerFinish p.natDegree)) none [] word.reverse
        ((polynomialSimpleMajorant p).eval word.length) (word.length + 1) [] := by
    apply Lax218471Proofs.RoutineComposition.cfg_ext
    · rfl
    · rfl
    · apply (powerEmbedding A).liftStacks_eq
      · intro k
        cases k <;>
          simp [boundary, data, powerEmbedding, unaryPowerCfg, unaryMulStacks]
      · intro k hk
        cases k with
        | inl k => exact False.elim (hk k rfl)
        | inr k => cases k <;> rfl
  rw [hstart, hend] at hrun
  have hfinish : (machine A p).step
      (boundary A p (.power (unaryPowerFinish p.natDegree)) none [] word.reverse
        ((polynomialSimpleMajorant p).eval word.length) (word.length + 1) []) =
      some (boundary A p .copyPayload none [] word.reverse
        ((polynomialSimpleMajorant p).eval word.length) (word.length + 1) []) := by
    simp [FinTM2.step, machine, TM2.step, code,
      unaryPowerProgram_finish_halt, Embedding.stmt, TM2.stepAux, boundary,
      powerEmbedding]
  exact hrun.trans (Runs.one hfinish)

/-- Copy the retained input back in its original order. -/
theorem payload_run (word : List A) (ticks multiplier : ℕ) :
    Runs (machine A p).step
      (boundary A p .copyPayload none [] word.reverse ticks multiplier [])
      (boundary A p .delimiter none [] [] ticks multiplier (word.map Sum.inr))
      (word.length + 1) := by
  have h := Transfer.runs (Δ := Alphabet A) (S := Control A)
    (F := SymbolMoveControl) (A := A) (L := Labels p)
    (Equiv.refl (Control A))
    (.inr .reversed) (.inr .output) (by simp)
    id Sum.inr .copyPayload (some .delimiter) (code A p) rfl
    (data A [] [] ticks multiplier []) (default : SymbolMoveControl)
    none word.reverse []
  have hstart : Transfer.cfg (Δ := Alphabet A) (S := Control A)
      (F := SymbolMoveControl) (A := A) (L := Labels p)
      (Equiv.refl (Control A))
      (.inr .reversed) (.inr .output) (data A [] [] ticks multiplier [])
      (some .copyPayload) default none word.reverse [] =
      boundary A p .copyPayload none [] word.reverse ticks multiplier [] := by
    apply Lax218471Proofs.RoutineComposition.cfg_ext
    · rfl
    · rfl
    · funext k
      cases k with
      | inl k => cases k <;> simp [Transfer.cfg, Transfer.data, boundary, data]
      | inr k => cases k <;> simp [Transfer.cfg, Transfer.data, boundary, data]
  have hend : Transfer.cfg (Δ := Alphabet A) (S := Control A)
      (F := SymbolMoveControl) (A := A) (L := Labels p)
      (Equiv.refl (Control A))
      (.inr .reversed) (.inr .output) (data A [] [] ticks multiplier [])
      (some .delimiter) default none []
      ((word.reverse.map (Sum.inr ∘ id)).reverse ++ []) =
      boundary A p .delimiter none [] [] ticks multiplier (word.map Sum.inr) := by
    apply Lax218471Proofs.RoutineComposition.cfg_ext
    · rfl
    · rfl
    · funext k
      cases k with
      | inl k => cases k <;> simp [Transfer.cfg, Transfer.data, boundary, data]
      | inr k => cases k <;>
          simp [Transfer.cfg, Transfer.data, boundary, data, List.map_reverse]
  rw [hstart, hend] at h
  simpa only [FinTM2.Cfg, FinTM2.step, machine, List.length_reverse] using h

/-- Prefix the delimiter and then the computed unary clock tokens. -/
theorem clock_run (word : List A) (ticks multiplier : ℕ) :
    Runs (machine A p).step
      (boundary A p .delimiter none [] [] ticks multiplier (word.map Sum.inr))
      (boundary A p .clearMultiplier none [] [] 0 multiplier
        (ClockedTM2.frame ticks word)) (ticks + 2) := by
  have hOutput : Function.update
      (data A [] [] ticks multiplier (word.map Sum.inr)) (.inr .output)
      (.inl true :: word.map Sum.inr) =
        data A [] [] ticks multiplier (.inl true :: word.map Sum.inr) := by
    funext k
    cases k with
    | inl k => cases k <;> simp [data]
    | inr k => cases k <;> simp [data]
  have hdelimiter : (machine A p).step
      (boundary A p .delimiter none [] [] ticks multiplier (word.map Sum.inr)) =
      some (boundary A p .emitClock none [] [] ticks multiplier
        (.inl true :: word.map Sum.inr)) := by
    simp [FinTM2.step, machine, TM2.step, TM2.stepAux, code, boundary, hOutput, data]
  have htransfer := Transfer.runs (Δ := Alphabet A) (S := Control A)
    (F := Option A) (A := SparseSymbol) (L := Labels p) (sparseRegister A)
    (.inl .source) (.inr .output) (by simp)
    id (fun _ : SparseSymbol => (Sum.inl false : Bool ⊕ A)) .emitClock (some .clearMultiplier)
    (code A p) rfl (data A [] [] 0 multiplier [])
    none none (unaryMarkers ticks) (.inl true :: word.map Sum.inr)
  have hstart : Transfer.cfg (Δ := Alphabet A) (S := Control A)
      (F := Option A) (A := SparseSymbol) (L := Labels p) (sparseRegister A) (.inl .source) (.inr .output)
      (data A [] [] 0 multiplier []) (some .emitClock) none none
      (unaryMarkers ticks) (.inl true :: word.map Sum.inr) =
      boundary A p .emitClock none [] [] ticks multiplier
        (.inl true :: word.map Sum.inr) := by
    apply Lax218471Proofs.RoutineComposition.cfg_ext
    · rfl
    · rfl
    · funext k
      cases k with
      | inl k => cases k <;> simp [Transfer.cfg, Transfer.data, boundary, data, unaryMarkers]
      | inr k => cases k <;> simp [Transfer.cfg, Transfer.data, boundary, data]
  have hend : Transfer.cfg (Δ := Alphabet A) (S := Control A)
      (F := Option A) (A := SparseSymbol) (L := Labels p) (sparseRegister A) (.inl .source) (.inr .output)
      (data A [] [] 0 multiplier []) (some .clearMultiplier) none none []
      (((unaryMarkers ticks).map ((fun _ : SparseSymbol => (Sum.inl false : Bool ⊕ A)) ∘ id)).reverse ++
        (.inl true :: word.map Sum.inr)) =
      boundary A p .clearMultiplier none [] [] 0 multiplier
        (ClockedTM2.frame ticks word) := by
    apply Lax218471Proofs.RoutineComposition.cfg_ext
    · rfl
    · rfl
    · funext k
      cases k with
      | inl k => cases k <;> simp [Transfer.cfg, Transfer.data, boundary, data, unaryMarkers]
      | inr k => cases k <;>
          simp [Transfer.cfg, Transfer.data, boundary, data,
            unaryMarkers, ClockedTM2.frame]
  rw [hstart, hend] at htransfer
  simpa [unaryMarkers, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    (Runs.one hdelimiter).trans htransfer

/-- Clear the unary length counter and reset the exact Mathlib halt boundary. -/
theorem clear_run (multiplier : ℕ) (output : List (Bool ⊕ A)) :
    Runs (machine A p).step
      (boundary A p .clearMultiplier none [] [] 0 multiplier output)
      (haltList (machine A p) output) (multiplier + 1) := by
  have hUpdate (oldCount newCount : ℕ) : Function.update
      (data A [] [] 0 oldCount output) (.inl .multiplier)
      (unaryMarkers newCount) = data A [] [] 0 newCount output := by
    funext k
    cases k with
    | inl k => cases k <;> simp [data]
    | inr k => cases k <;> simp [data]
  have hZeroUpdate : Function.update (data A [] [] 0 0 output)
      (.inl .multiplier) [] = data A [] [] 0 0 output := by
    simpa only [unaryMarkers, List.replicate_zero] using hUpdate 0 0
  have hFinal : data A [] [] 0 0 output = (haltList (machine A p) output).stk := by
    funext k
    cases k with
    | inl k => cases k <;> simp [data, unaryMarkers, haltList, machine]
    | inr k => cases k <;> simp [data, unaryMarkers, haltList, machine]
  have aux : ∀ (multiplier : ℕ) (held : Option SparseSymbol),
      Runs (machine A p).step
        (⟨some .clearMultiplier, (⟨held⟩, none),
          data A [] [] 0 multiplier output⟩ : Cfg A p)
        (haltList (machine A p) output) (multiplier + 1) := by
    intro multiplier
    induction multiplier with
    | zero =>
        intro held
        apply Runs.one
        change some (⟨none, initialControl A,
          Function.update (data A [] [] 0 0 output) (.inl .multiplier) []⟩ : Cfg A p) =
            some (haltList (machine A p) output)
        rw [hZeroUpdate]
        exact congrArg
          (fun contents => some (⟨none, initialControl A, contents⟩ : Cfg A p)) hFinal
    | succ multiplier ih =>
        intro held
        have hs : (machine A p).step
            (⟨some .clearMultiplier, (⟨held⟩, none),
              data A [] [] 0 (multiplier + 1) output⟩ : Cfg A p) =
            some (⟨some .clearMultiplier, (⟨some .wordEnd⟩, none),
              data A [] [] 0 multiplier output⟩ : Cfg A p) := by
          change some (⟨some .clearMultiplier, (⟨some .wordEnd⟩, none),
            Function.update (data A [] [] 0 (multiplier + 1) output)
              (.inl .multiplier) (unaryMarkers multiplier)⟩ : Cfg A p) = _
          rw [hUpdate (multiplier + 1) multiplier]
        simpa [Nat.add_assoc] using Runs.cons hs (ih (some .wordEnd))
  have hstate : (⟨(default : SymbolMoveControl).held⟩ : SymbolMoveControl) = default := by
    rfl
  simpa only [boundary, hstate] using aux multiplier (default : SymbolMoveControl).held

/-- Complete exact run of the polynomial unary clock producer. -/
theorem run (word : List A) :
    ∃ steps ≤ (time p).eval word.length,
      Runs (machine A p).step (initList (machine A p) word)
        (haltList (machine A p) (result A p word)) steps := by
  let ticks := (polynomialSimpleMajorant p).eval word.length
  have hseed := seed_run A p word
  have hscan := scan_run A p word [] (polyCoeffSum p) 1 none []
  simp only [List.append_nil, Nat.one_add] at hscan
  have hpower := power_run A p word
  have hpayload := payload_run A p word ticks (word.length + 1)
  have hclock := clock_run A p word ticks (word.length + 1)
  have hclear := clear_run A p (word.length + 1) (ClockedTM2.frame ticks word)
  refine ⟨1 + (word.length + 1) +
      ((simpleMajorantEvalCostPolynomial p).eval word.length + 1) +
      (word.length + 1) + (ticks + 2) + (word.length + 2), ?_, ?_⟩
  · simp [time, ticks]
    omega
  · have htrace := hseed.trans (hscan.trans (hpower.trans
        (hpayload.trans (hclock.trans hclear))))
    convert htrace using 1 <;>
      simp [result, ticks, List.append_nil, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] <;> omega

/-- The clock is generated on every word, with all work alphabets finite. -/
theorem finitePolytime :
    FinitePolytime (id : List A → List A)
      (id : List (Bool ⊕ A) → List (Bool ⊕ A)) (result A p) := by
  refine ⟨{
    tm := machine A p
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := time p
    outputsFun := ?_
    workingAlphabetFinite := alphabetFinite A p }⟩
  intro word
  apply Classical.choice
  obtain ⟨steps, hsteps, hrun⟩ := run A p word
  refine ⟨⟨⟨steps, ?_⟩, hsteps⟩⟩
  change (fun cfg => cfg.bind (machine A p).step)^[steps]
      (some (initList (machine A p) (word.map id))) =
    some (haltList (machine A p) ((result A p word).map id))
  rw [List.map_id,List.map_id]
  exact hrun.iterate

end

end FairDivision.Optimization.PolynomialClockTM2
