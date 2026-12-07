import Complexitylib.Models.TuringMachine.OutputSemantics
import ArithmeticPrograms.Machines.BooleanWordCodecsTM2

/-! A single finite multitape machine on the fixed two-bit spelling of the original natural-word symbols. -/
set_option autoImplicit false
namespace FairDivision.Optimization.CanonicalWordTime
open Complexity Lax759944.BinaryWordEncoding BooleanWordCodecsTM2
def word (xs : List ℕ) := encodeSymbols (encode xs)
def Runs {α : Type} (input output : α→List Bool) (bound : α→ℕ) : Prop :=
  ∃ (k : ℕ) (tm : TM k), ∀ a, tm.ProducesInTime (input a) (output a) (bound a)
def Computer {α : Type} (input output : α→List ℕ) (bound : α→ℕ) : Prop :=
  Runs (word ∘ input) (word ∘ output) bound
theorem realizes {α : Type} {input output : α→List ℕ} {bound : α→ℕ} (h : Computer input output bound) :
    ∃ (k : ℕ) (tm : TM k), ∀ a, ∃ cfg steps, steps≤bound a ∧ tm.reachesIn steps (tm.initCfg (word (input a))) cfg ∧
      tm.halted cfg ∧ cfg.output.HasOutput (word (output a)) := by
  exact h
end FairDivision.Optimization.CanonicalWordTime
