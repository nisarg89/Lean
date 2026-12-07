import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrepareFromInputDynamicRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryDecodeSize
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryHeight
import Mathlib.Tactic

/-!
# Uniform FE LP preparation from an arbitrary accepted word spelling

The raw decoder may accept nonreduced rational triples. Its existing
size theorem shows that the decoded query's canonical binary encoding
is no larger than the physical input. Thus one height `2^L`, with
`L = bitSize xs`, bounds every query scalar and approximate coordinate.
This bridge does not assume the raw spelling is canonical.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTPrepareDecodedBitsDynamicRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.LinearProgram
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamEllipsoidStep
open Lax109476Proofs.RationalArithmeticBounds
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

/-- All nonnumeric hypotheses are supplied by the decoded query and
the physical input's bit length. The remaining guards are explicit
polynomial natural-number expressions under a common machine bound. -/
theorem prepare_decoded_dynamic_spec
    (xs : List ℕ) (q : SpernerQPPaddedKKTQuery)
    (hdecode : decodeSpernerQPPaddedKKTQuery xs = some q)
    (B : ℕ)
    (hDB : q.D < B) (hCB : q.C < B)
    (hFlatB : F q < B) (h7 : 7 < B)
    (hCountGuard : 100 * (H xs + 4) ^ 2 < B)
    (hRhsWord : 2 * (4 * H xs ^ 5) ^ 2 + 3 < B)
    (hLPWord : 4 * H xs ^ 6 < B)
    (hAddWord : 2 * M xs ^ 2 + 3 < B)
    (hMaskWord : 0 < q.D → 0 < q.C →
      2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
        (2 * M xs ^ 2 + 1) + 3 < B) :
    Spec B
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
  let L := bitSize xs
  have hcanonical : bitSize q.encode ≤ L :=
    spernerQPPaddedKKTQuery_decode_bitSize_le xs q hdecode
  obtain ⟨hv, hρ, hM₀, hlam, hw, hxi, hprice, _⟩ :=
    q.height_of_bitSize L hcanonical
  obtain ⟨hnBits, hmBits⟩ := q.dimensions_le_bitSize
  have hSmall : L < 2 ^ L := Nat.lt_two_pow_self
  have hn : q.n ≤ H xs := hnBits.trans (hcanonical.trans hSmall.le)
  have hm : q.m ≤ H xs := hmBits.trans (hcanonical.trans hSmall.le)
  have hH : 1 ≤ H xs := by
    dsimp [H]
    exact Nat.one_le_pow (bitSize xs) 2 (by omega)
  exact SpernerQPPaddedKKTPrepareFromInputDynamicRAM.prepare_from_input_dynamic_spec
    B (H xs) (H xs) q hH hH hn hm hρ hw hv hM₀ hlam
    hxi hprice hDB hCB hFlatB h7 hCountGuard hRhsWord
    hLPWord hAddWord hMaskWord

end FairDivision.FE.SpernerQPPaddedKKTPrepareDecodedBitsDynamicRAM
