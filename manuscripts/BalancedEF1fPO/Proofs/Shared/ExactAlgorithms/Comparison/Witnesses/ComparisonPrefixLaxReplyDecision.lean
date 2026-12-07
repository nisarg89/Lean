import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxWitness
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonLaxDimensions
import ArithmeticPrograms.LinearProgramming.LaxOptimalCertificateRamReader
import Mathlib.Tactic

/-!
# Two-coordinate decision from the exact Lax optimal reply

The split-variable common-margin objective is a difference of just two
primal coordinates.  The costed reply parser can therefore read the
published optimal payload once, inspect those two rational cells, and
retain the whole primal block only for a completed face.  This source
bridge removes a general rational dot-product from the controller.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram
open Lax109476.RationalEncoding
open Lax109476.RationalCertificates

/-- The exact two numeric addresses in the Lax primal block. -/
def comparisonLaxMarginPositiveIndex (n : ℕ) (anchor : Fin n) :
    Fin (comparisonLaxColumns n anchor) :=
  comparisonLaxVarCode n anchor (.inl (.inr ()))

def comparisonLaxMarginNegativeIndex (n : ℕ) (anchor : Fin n) :
    Fin (comparisonLaxColumns n anchor) :=
  comparisonLaxVarCode n anchor (.inr (.inr ()))

/-- A pure predicate on the canonical optimal payload, requiring only
two rational comparisons. -/
def comparisonLaxPrimalMarginPositive
    {n : ℕ} (anchor : Fin n)
    (x : Fin (comparisonLaxColumns n anchor) → ℚ) : Bool :=
  decide (x (comparisonLaxMarginNegativeIndex n anchor) <
    x (comparisonLaxMarginPositiveIndex n anchor))

/-- The mathematical Boolean assigned to any canonical solver
certificate.  Nonoptimal tags are rejected. -/
def comparisonLaxCertificateBit
    {n m : ℕ} (anchor : Fin n)
    (cert : Certificate
      (comparisonLaxRows n m anchor)
      (comparisonLaxColumns n anchor)) : ℕ :=
  match cert with
  | .optimal x _ =>
      if comparisonLaxPrimalMarginPositive anchor x then 1 else 0
  | .infeasible _ => 0
  | .unbounded _ _ => 0

/-- The objective computed by the published LP format equals the
subtraction of the two selected primal cells. -/
theorem comparisonLax_primalValue_two_cells
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (x : Fin (comparisonLaxColumns n anchor) → ℚ) :
    primalValue (comparisonPrefixLaxProgram w anchor R k s) x =
      x (comparisonLaxMarginPositiveIndex n anchor) -
        x (comparisonLaxMarginNegativeIndex n anchor) := by
  dsimp only [comparisonLaxColumns] at x
  let z := LaxFiniteLP.fromFin (comparisonLaxVarCode n anchor) x
  have h := comparisonPrefixLax_primalValue_eq_margin
    w anchor R k s z
  dsimp only [z] at h
  rw [LaxFiniteLP.toFin_fromFin] at h
  simpa [z, comparisonLaxSplitPoint,
    comparisonLaxMarginPositiveIndex,
    comparisonLaxMarginNegativeIndex,
    LaxFiniteLP.fromFin] using h

/-- The scalar test used by the mathematical witness is exactly the
single two-cell comparison needed by the physical reply parser. -/
theorem comparisonLaxPrimalMarginPositive_iff
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (x : Fin (comparisonLaxColumns n anchor) → ℚ) :
    comparisonLaxPrimalMarginPositive anchor x = true ↔
      0 < primalValue
        (comparisonPrefixLaxProgram w anchor R k s) x := by
  rw [comparisonLax_primalValue_two_cells]
  simp [comparisonLaxPrimalMarginPositive]

/-- Tag parser and two-coordinate face decision on the actual reply
words.  The optimal vector is retained for completed-face output. -/
def comparisonLaxParsedReply
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (reply : List ℕ) :
    Option (Fin (comparisonLaxColumns n anchor) → ℚ) :=
  match FairDivision.Optimization.LaxCertificateDecoder.readCertificate
      (Fintype.card (ComparisonLaxSplitRow n m anchor))
      (Fintype.card (ComparisonLaxSplitVar n anchor)) reply with
  | some (.optimal x _) =>
      if comparisonLaxPrimalMarginPositive anchor x then some x
      else none
  | _ => none

/-- On the exact solver reply, the specialized parser returns a primal
block precisely when the prior solver-based face witness exists. -/
theorem comparisonLaxParsedReply_isSome
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    (comparisonLaxParsedReply w anchor R k s
      (Lax109476Proofs.RamUniformSolver.solve
        (encodeProgram
          (comparisonPrefixLaxProgram w anchor R k s)))).isSome =
      (comparisonPrefixLaxWitness w anchor R k s).isSome := by
  unfold comparisonLaxParsedReply comparisonPrefixLaxWitness
  cases hcert :
      FairDivision.Optimization.LaxCertificateDecoder.readCertificate
        (Fintype.card (ComparisonLaxSplitRow n m anchor))
        (Fintype.card (ComparisonLaxSplitVar n anchor))
        (Lax109476Proofs.RamUniformSolver.solve
          (encodeProgram
            (comparisonPrefixLaxProgram w anchor R k s))) with
  | none => simp [comparisonLaxRows, comparisonLaxColumns, hcert]
  | some cert =>
      cases cert with
      | infeasible y =>
          simp [comparisonLaxRows, comparisonLaxColumns, hcert]
      | unbounded x d =>
          simp [comparisonLaxRows, comparisonLaxColumns, hcert]
      | optimal x y =>
          by_cases hp : 0 < primalValue (comparisonPrefixLaxProgram w anchor R k s) x
          · have hb := (comparisonLaxPrimalMarginPositive_iff w anchor R k s x).mpr hp
            simp [hcert,hp,hb] <;> rfl
          · have hb : ¬ comparisonLaxPrimalMarginPositive anchor x = true :=
              fun h => hp ((comparisonLaxPrimalMarginPositive_iff w anchor R k s x).mp h)
            simp [hcert,hp,hb] <;> rfl

/-- Recover the exact free face point from a successful specialized
optimal payload. -/
def comparisonLaxParsedPoint
    {n : ℕ} (anchor : Fin n)
    (x : Fin (comparisonLaxColumns n anchor) → ℚ) :
    ComparisonMarginColumn n anchor → ℚ :=
  comparisonLaxSplitPoint
    (LaxFiniteLP.fromFin (comparisonLaxVarCode n anchor) x)

/-- A successful specialized parse has the same point as the solver
witness used by the face-to-assignment theorem. -/
theorem comparisonLaxParsedReply_point
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (x : Fin (comparisonLaxColumns n anchor) → ℚ)
    (hx : comparisonLaxParsedReply w anchor R k s
      (Lax109476Proofs.RamUniformSolver.solve
        (encodeProgram
          (comparisonPrefixLaxProgram w anchor R k s))) = some x) :
    comparisonPrefixLaxWitness w anchor R k s =
      some (comparisonLaxParsedPoint anchor x) := by
  dsimp only [comparisonLaxColumns] at x
  unfold comparisonLaxParsedReply at hx
  unfold comparisonPrefixLaxWitness
  cases hcert :
      FairDivision.Optimization.LaxCertificateDecoder.readCertificate
        (Fintype.card (ComparisonLaxSplitRow n m anchor))
        (Fintype.card (ComparisonLaxSplitVar n anchor))
        (Lax109476Proofs.RamUniformSolver.solve
          (encodeProgram
            (comparisonPrefixLaxProgram w anchor R k s))) with
  | none => simp [hcert] at hx
  | some cert =>
      cases cert with
      | infeasible y => simp [hcert] at hx
      | unbounded z d => simp [hcert] at hx
      | optimal z y =>
          by_cases hp : comparisonLaxPrimalMarginPositive anchor z
          · have heq : z = x := by
              apply Option.some.inj
              simpa only [comparisonLaxColumns, hcert, hp, if_pos] using hx
            subst x
            have hpositive :
                0 < primalValue
                  (comparisonPrefixLaxProgram w anchor R k s) z :=
              (comparisonLaxPrimalMarginPositive_iff
                w anchor R k s z).mp hp
            simp [comparisonLaxRows, comparisonLaxColumns,
              hcert, hpositive, comparisonLaxParsedPoint]
          · simp [hcert, hp] at hx

end FairDivision.FE
