import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrepareDecodedBitsDynamicRAM
import Mathlib.Tactic

/-!
# One explicit uniform RAM value bound for every accepted FE query

A sum of the finitely many positive guard expressions dominates every
word used by the concrete mask and LP preparation command. Its terms
are fixed-degree polynomials in the decoded header values and in
`2^(bitSize xs)`. A later resource lemma bounds its binary length by
a polynomial in the physical input's bit length.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTPrepareExplicitBoundDynamicRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.LinearProgram
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamEllipsoidStep
open Lax759944.BinaryWordEncoding
open FairDivision.Optimization
open FairDivision.FE

private def R (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTRowCount q.n q.m
private def S (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTSplitCount q.n q.m
private def N (q : SpernerQPPaddedKKTQuery) :=
  spernerQPRowCount q.n q.m
private def F (q : SpernerQPPaddedKKTQuery) :=
  R q * S q + R q + S q
private def H (xs : List ℕ) := 2 ^ bitSize xs
private def M (xs : List ℕ) :=
  SpernerQPConcreteMaskOperandHeight.operandCap (H xs) (H xs)
private def P (q : SpernerQPPaddedKKTQuery) :
    Program ℚ (R q) (S q) :=
  spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
    (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
      q.x q.D q.C)

/-- The extra 10 covers all fixed Boolean literals and strictness. -/
def valueBound (xs : List ℕ) (q : SpernerQPPaddedKKTQuery) : ℕ :=
  10 + q.D + q.C + F q +
    100 * (H xs + 4) ^ 2 +
    (2 * (4 * H xs ^ 5) ^ 2 + 3) +
    4 * H xs ^ 6 +
    (2 * M xs ^ 2 + 3) +
    (2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
      (2 * M xs ^ 2 + 1) + 3)

/-- Every accepted FE query has a completed exact tape-producing run at
this single explicit natural value bound. -/
theorem prepare_decoded_explicit_bound_dynamic_spec
    (xs : List ℕ) (q : SpernerQPPaddedKKTQuery)
    (hdecode : decodeSpernerQPPaddedKKTQuery xs = some q) :
    Spec (valueBound xs q)
      (fun σ => q.Represented σ ∧
        (σ.arrs "fe.mask").length = N q ∧
        σ.vars "mask.count" = N q ∧
        Extents "fe.lp" (flatProgramData (P q)).length σ ∧
        σ.vars "build.count" = (flatProgramData (P q)).length)
      (SpernerQPPaddedKKTConcretePrepareDynamicRAM.prepareConcreteDynamic)
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram (P q))
      ((SpernerQPConcreteMaskBitTotalRAM.maskCostTotal
          (H xs) (M xs) + 11) * N q +
        (SpernerQPPaddedKKTRepeatableDatumRAM.repeatableCost (H xs) + 91) *
          (flatProgramData (P q)).length + 144) := by
  apply SpernerQPPaddedKKTPrepareDecodedBitsDynamicRAM.prepare_decoded_dynamic_spec
    xs q hdecode (valueBound xs q)
  · unfold valueBound; omega
  · unfold valueBound; omega
  · change F q < valueBound xs q; unfold valueBound; omega
  · unfold valueBound; omega
  · change 100 * (H xs+4)^2 < valueBound xs q; unfold valueBound; omega
  · change 2*(4*H xs^5)^2+3 < valueBound xs q; unfold valueBound; omega
  · change 4*(H xs)^6 < valueBound xs q; unfold valueBound; omega
  · change 2*(M xs)^2+3 < valueBound xs q; unfold valueBound; omega
  · intro _ _
    change 2*(SpernerQPSlackThresholdCompareRAM.scale q.D q.C)^2*(2*(M xs)^2+1)+3 < valueBound xs q
    unfold valueBound; omega

end FairDivision.FE.SpernerQPPaddedKKTPrepareExplicitBoundDynamicRAM
