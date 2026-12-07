import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryDecodeSize
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryLPBits
import ArithmeticPrograms.LinearProgramming.Machines.LaxExactLPCallTM2
import Lax218471Proofs.Combinators

/-!
# Polynomial LP input and reply size on every raw FE query word list

The prepared LP is bounded by the physical input's binary size even when
the decoded rational triples were not reduced.  This reuses Lax's decoding
size bounds and removes the need for a whole-tape canonicality comparison.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax759944.BinaryWordEncoding
open Lax218471.PolynomialTime Polynomial
open FairDivision.Optimization.LaxExactLPCallTM2

theorem spernerQPPaddedKKTPrepareWords_bitSize_le
    (words : List ℕ) :
    bitSize (spernerQPPaddedKKTPrepareWords words) ≤
      spernerQPPaddedKKTQueryLPBitCap (bitSize words) := by
  unfold spernerQPPaddedKKTPrepareWords
  cases hdecode : decodeSpernerQPPaddedKKTQuery words with
  | none =>
      simp [spernerQPPaddedKKTQueryLPBitCap]
  | some q =>
      exact q.programWords_bitSize_le _
        (spernerQPPaddedKKTQuery_decode_bitSize_le words q hdecode)

theorem spernerQPPaddedKKTRawSolverOutput_bitSize_poly :
    ∃ p : Polynomial ℕ, ∀ words : List ℕ,
      bitSize (Lax109476Proofs.RamUniformSolver.solve
        (spernerQPPaddedKKTPrepareWords words)) ≤
        p.eval (bitSize words) := by
  have hinputCap := spernerQPPaddedKKTQueryLPBitCap_polynomial
  unfold Lax109476Proofs.RamResourcePolynomial.HasPolynomial at hinputCap
  obtain ⟨inputPoly, hinputPoly⟩ := hinputCap
  obtain ⟨solverPoly, hsolverPoly⟩ := solver_output_bitSize_poly
  refine ⟨solverPoly.comp inputPoly, ?_⟩
  intro words
  have hinput :
      bitSize (spernerQPPaddedKKTPrepareWords words) ≤
        inputPoly.eval (bitSize words) := by
    calc
      _ ≤ spernerQPPaddedKKTQueryLPBitCap (bitSize words) :=
        spernerQPPaddedKKTPrepareWords_bitSize_le words
      _ = inputPoly.eval (bitSize words) :=
        (hinputPoly _).symm
  calc
    bitSize (Lax109476Proofs.RamUniformSolver.solve
        (spernerQPPaddedKKTPrepareWords words)) ≤
        solverPoly.eval
          (bitSize (spernerQPPaddedKKTPrepareWords words)) :=
      hsolverPoly _
    _ ≤ solverPoly.eval (inputPoly.eval (bitSize words)) :=
      Lax218471Proofs.PolynomialBounds.eval_mono solverPoly hinput
    _ = (solverPoly.comp inputPoly).eval (bitSize words) := by
      simp only [eval_comp]

end FairDivision.FE
