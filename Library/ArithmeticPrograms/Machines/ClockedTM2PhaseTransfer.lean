import ArithmeticPrograms.Machines.ClockedTM2Cleanup

/-!
# Existing exact stack transfers in the clock wrapper

These are direct instances of the licensed transfer theorem. Input and output
symbols are copied twice so neither changes its order. Every copy includes
its final empty-stack test in the displayed transition count.

-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.ClockedTM2

open Turing Lax218471Proofs

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]
  [Inhabited A] [Inhabited B]
  (computer : TM2ComputableAux A B)

local instance transferSourceStackFinite : Fintype computer.tm.K := computer.tm.kFin
local instance transferSourceLabelFinite : Fintype computer.tm.Λ := computer.tm.ΛFin
local instance transferSourceControlFinite : Fintype computer.tm.σ := computer.tm.σFin

theorem restore_input_run
    (base : StackData computer) (saved : ARegisterFrame computer)
    (head : Option A) (xs : List A)
    (ys : List (computer.tm.Γ computer.tm.k₀)) :
    Runs (machine computer).step
      (Transfer.cfg (registerA computer) (.inr .reverseInput)
        (.inl computer.tm.k₀) base (some .restoreInput) saved head xs ys)
      (Transfer.cfg (registerA computer) (.inr .reverseInput)
        (.inl computer.tm.k₀) base (some (.source computer.tm.main))
        saved none []
        ((xs.map computer.inputAlphabet.symm).reverse ++ ys))
      (xs.length + 1) := by
  simpa only [FinTM2.step, machine, FinTM2.Cfg,
    Function.comp_def, id_eq] using
    Transfer.runs (J := Stack computer) (Δ := Alphabet computer)
      (S := Control computer) (F := ARegisterFrame computer)
      (A := A) (L := Labels computer)
      (registerA computer) (.inr .reverseInput)
      (.inl computer.tm.k₀) (by simp)
      id computer.inputAlphabet.symm .restoreInput
      (some (.source computer.tm.main)) (code computer) rfl
      base saved head xs ys

theorem reverse_output_run
    (base : StackData computer) (saved : BRegisterFrame computer)
    (head : Option B)
    (xs : List (computer.tm.Γ computer.tm.k₁)) (ys : List B) :
    Runs (machine computer).step
      (Transfer.cfg (registerB computer) (.inl computer.tm.k₁)
        (.inr .reverseOutput) base (some .reverseOutput) saved head xs ys)
      (Transfer.cfg (registerB computer) (.inl computer.tm.k₁)
        (.inr .reverseOutput) base (some .restoreOutput) saved none []
        ((xs.map computer.outputAlphabet).reverse ++ ys))
      (xs.length + 1) := by
  simpa only [FinTM2.step, machine, FinTM2.Cfg,
    Function.comp_def, id_eq] using
    Transfer.runs (J := Stack computer) (Δ := Alphabet computer)
      (S := Control computer) (F := BRegisterFrame computer)
      (A := B) (L := Labels computer)
      (registerB computer) (.inl computer.tm.k₁)
      (.inr .reverseOutput) (by simp)
      computer.outputAlphabet id .reverseOutput (some .restoreOutput)
      (code computer) rfl base saved head xs ys

theorem restore_output_run
    (base : StackData computer) (saved : BRegisterFrame computer)
    (head : Option B) (xs ys : List B) :
    Runs (machine computer).step
      (Transfer.cfg (registerB computer) (.inr .reverseOutput)
        (.inr .output) base (some .restoreOutput) saved head xs ys)
      (Transfer.cfg (registerB computer) (.inr .reverseOutput)
        (.inr .output) base (some (cleanupStart computer))
        saved none [] (xs.reverse ++ ys))
      (xs.length + 1) := by
  simpa only [FinTM2.step, machine, FinTM2.Cfg,
    Function.comp_def, id_eq, List.map_id, List.map_id'] using
    Transfer.runs (J := Stack computer) (Δ := Alphabet computer)
      (S := Control computer) (F := BRegisterFrame computer)
      (A := B) (L := Labels computer)
      (registerB computer) (.inr .reverseOutput)
      (.inr .output) (by simp)
      id id .restoreOutput (some (cleanupStart computer))
      (code computer) rfl base saved head xs ys

end

end FairDivision.Optimization.ClockedTM2
