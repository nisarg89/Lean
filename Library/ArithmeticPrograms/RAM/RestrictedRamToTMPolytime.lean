import ArithmeticPrograms.RAM.FiniteRamToTM

/-!
# Typed restricted current-RAM-to-TM transport

This bridge reuses the native current-to-legacy lowering, cell-to-microcode
translation, and the existing stack simulator. A current RAM program cannot
be supplied directly to that simulator: their instruction types differ.
The all-sufficient-width premise is the same premise as the published RAM
polynomial-time predicate and permits reserving the input snapshot.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax759944.BinaryWordEncoding
open FairDivision.Optimization.FiniteTM2

/-- Typed native current-RAM transport retaining the actual simulator's
finite working alphabets. -/
theorem restrictedRamToFiniteTMPolytime
    {α β : Type} (ea : α → List ℕ) (eb : β → List ℕ)
    (f : α → β) (p : Lax808846.Ram.Program)
    (wordBound timeBound : Polynomial ℕ)
    (hspec : ∀ a : α,
      let x := ea a
      let y := eb (f a)
      Lax759944.RamPolytime.FitsInWords
        (wordBound.eval (bitSize x)) ((x.length :: x) ++ y) ∧
      ∀ w, wordBound.eval (bitSize x) ≤ w →
        ∃ t ≤ timeBound.eval (bitSize x),
          Lax808846.Ram.RunsTo w p (x.length :: x) y t) :
    FinitePolytime (fun a => encode (ea a)) (fun b => encode (eb b)) f :=
  FairDivision.Optimization.FiniteRamToTM.of_uniform_current_runs
    ea eb f p wordBound timeBound hspec

/-- Forget only the extra alphabet data; the concrete computer is unchanged. -/
theorem restrictedRamToTMPolytime
    {α β : Type} (ea : α → List ℕ) (eb : β → List ℕ)
    (f : α → β) (p : Lax808846.Ram.Program)
    (wordBound timeBound : Polynomial ℕ)
    (hspec : ∀ a : α,
      let x := ea a
      let y := eb (f a)
      Lax759944.RamPolytime.FitsInWords
        (wordBound.eval (bitSize x)) ((x.length :: x) ++ y) ∧
      ∀ w, wordBound.eval (bitSize x) ≤ w →
        ∃ t ≤ timeBound.eval (bitSize x),
          Lax808846.Ram.RunsTo w p (x.length :: x) y t) :
    Lax218471.PolynomialTime.Polytime
      (fun a => encode (ea a)) (fun b => encode (eb b)) f :=
  (restrictedRamToFiniteTMPolytime ea eb f p wordBound timeBound hspec).toPolytime

end FairDivision.FE
