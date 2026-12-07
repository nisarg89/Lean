import ArithmeticPrograms.LinearProgramming.LaxExactLPRuntimeComposition
import ArithmeticPrograms.RAM.FiniteRamToTM
import Lax218471Proofs.Combinators
import Lax759944Proofs.ForwardRamToTM
import Lax109476Proofs.RamUniformSolver
import Mathlib.Tactic

/-!
# Reusable costed call to Lax's exact rational LP solver

The imported solver has a verified polynomial word-RAM runtime and a
verified polynomial TM2 implementation. The licensed subroutine system
therefore permits a one-instruction call whose argument and reply are
the exact binary encoding of the solver's native word lists. A single
polynomial bounds the reply's binary length for every input list.

This shared module is  An
application must still implement its own input encoder and output parser
in the surrounding machine program.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxExactLPCallTM2

open Lax109476.LinearProgram Lax109476.RationalEncoding
open Lax759944.BinaryWordEncoding
open Lax218471.PolynomialTime Lax218471.Programs
open Lax218471.Subroutine Lax218471.Substitution

abbrev SolverSymbol := Lax759944.BinaryWordEncoding.Symbol

/-- Graph contract for the published uniform exact LP solver. -/
def solverContract (_ : Unit) : List SolverSymbol → List SolverSymbol → Prop :=
  Graph encode encode Lax109476Proofs.RamUniformSolver.solve

/-- The verified solver satisfies the subroutine library interface. -/
theorem solverLibrary :
    ∀ i : Unit, Nonempty (Implementation (solverContract i)) := by
  intro _
  have hpoly : Polytime encode encode
      Lax109476Proofs.RamUniformSolver.solve :=
    Lax759944Proofs.ForwardRamToTM.ramPolytime_to_turingPolytime
      Lax109476Proofs.RamUniformSolver.polynomial_time
  exact Lax218471Proofs.Combinators.graph_realizable hpoly

/-- The exact LP library keeps the actual simulator's finite private
alphabets, as required by the public TM2-to-FP transfer theorem. -/
theorem solverFiniteLibrary :
    ∀ i : Unit, Nonempty
      (FairDivision.Optimization.FiniteTM2.FiniteImplementation (solverContract i)) := by
  intro _
  have hpoly := FairDivision.Optimization.FiniteRamToTM.of_ramPolytime
    Lax109476Proofs.RamUniformSolver.polynomial_time
  exact hpoly.graph_realizable

/-- One structured source instruction invokes the exact solver. -/
def oneCall : Lax218471.Programs.Program Unit SolverSymbol Unit Unit :=
  .call () ()

/-- One call runs in one source instruction whenever the chosen stack
budget bounds the argument and reply binary encodings. -/
theorem oneCall_exec (words : List ℕ) (size : ℕ)
    (hinput : bitSize words ≤ size)
    (hreply : bitSize (Lax109476Proofs.RamUniformSolver.solve words) ≤ size) :
    Executes solverContract size oneCall
      (ioStore () () (encode words))
      (ioStore () ()
        (encode (Lax109476Proofs.RamUniformSolver.solve words))) 1 := by
  have hgraph : solverContract () (encode words)
      (encode (Lax109476Proofs.RamUniformSolver.solve words)) :=
    ⟨words, rfl, rfl⟩
  have hcall := Executes.call (R := solverContract) (σ := Unit)
    () () (ioStore () () (encode words))
    (encode (Lax109476Proofs.RamUniformSolver.solve words))
    hgraph (by simpa [ioStore, bitSize] using hinput)
    (by simpa only [bitSize] using hreply)
  rw [Lax218471Proofs.Combinators.store_replace ()
    (encode words)
    (encode (Lax109476Proofs.RamUniformSolver.solve words))] at hcall
  exact hcall

/-- Uniform polynomial output-length bound for the actual solver,
including malformed input word lists. -/
theorem solver_output_bitSize_poly :
    ∃ p : Polynomial ℕ, ∀ words : List ℕ,
      bitSize (Lax109476Proofs.RamUniformSolver.solve words) ≤
        p.eval (bitSize words) := by
  have hpoly : Polytime encode encode
      Lax109476Proofs.RamUniformSolver.solve :=
    Lax759944Proofs.ForwardRamToTM.ramPolytime_to_turingPolytime
      Lax109476Proofs.RamUniformSolver.polynomial_time
  obtain ⟨p, hp⟩ := Lax218471Proofs.Combinators.output_size hpoly
  exact ⟨p, fun words => by simpa only [bitSize] using hp words⟩

/-- The single call has one uniform polynomial stack budget. -/
theorem oneCall_polyBudget :
    ∃ p : Polynomial ℕ, ∀ words : List ℕ,
      Executes solverContract
        (bitSize words + p.eval (bitSize words)) oneCall
        (ioStore () () (encode words))
        (ioStore () ()
          (encode (Lax109476Proofs.RamUniformSolver.solve words))) 1 := by
  obtain ⟨p, hp⟩ := solver_output_bitSize_poly
  refine ⟨p, ?_⟩
  intro words
  exact oneCall_exec words _ (by omega) (by have := hp words; omega)

/-- Every exact rational LP instance can be supplied to this same
one-instruction solver call after its encoded word list is constructed. -/
theorem programCall_polyBudget :
    ∃ p : Polynomial ℕ,
      ∀ (r s : ℕ) (P : Program ℚ r s),
        let words := encodeProgram P
        Executes solverContract
          (bitSize words + p.eval (bitSize words)) oneCall
          (ioStore () () (encode words))
          (ioStore () ()
            (encode (Lax109476Proofs.RamUniformSolver.solve words))) 1 := by
  obtain ⟨p, hp⟩ := oneCall_polyBudget
  exact ⟨p, fun _ _ P => hp (encodeProgram P)⟩

end FairDivision.Optimization.LaxExactLPCallTM2
