import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPConcreteRowSlackRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPTightMaskOneRowTotalRAM
import Mathlib.Tactic

/-!
# Complete FE active-mask bit on every decoded query

This sibling of the positive-cap selector handles zero `D` or `C` via
the zero-threshold comparator, preserving the pure total query grammar.
The positive-cap branch retains the cross-product implementation.

 The positive-only
selector is retained temporarily for a focused later audit; released
sources should share the common row-slack proof without duplication.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPConcreteMaskBitTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

private def N (q : SpernerQPPaddedKKTQuery) :=
  spernerQPRowCount q.n q.m

def selectConcreteMaskBitTotal : Com :=
  SpernerQPTightMaskOneRowTotalRAM.selectMaskBitTotal
    SpernerQPConcreteRowSlackRAM.selectRowSlack

def maskCostTotal (H M : ℕ) : ℕ :=
  360 * (4 * H ^ 5).size + 144 * M.size + 1180

set_option maxRecDepth 4096 in
theorem selectConcreteMaskBitTotal_spec (B H M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (hH : 1 ≤ H) (hn : q.n ≤ H)
    (hρ : Height q.rho H)
    (hw : ∀ j, Height (q.w j) H)
    (hv : ∀ j g, Height (q.v j g) H)
    (hM₀ : Height q.M₀ H)
    (hxi : ∀ j, Height (q.x.xi j) M)
    (hprice : ∀ g, Height (q.x.price g) M)
    (hvalue : ∀ i : Fin (N q), Height
      (spernerQPRowValueByKind q.x
        (SpernerQPBaseRowKindRAM.baseKind q.n q.m i.val)
        (SpernerQPBaseRowKindRAM.baseLocal q.n q.m i.val)) M)
    (hb : ∀ i : Fin (N q), Height
      (spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w i.val) M)
    (hRows : N q < B) (h7 : 7 < B)
    (hDB : q.D < B) (hCB : q.C < B)
    (hRhsWord : 2 * (4 * H ^ 5) ^ 2 + 3 < B)
    (hWord : 2 * M ^ 2 + 3 < B)
    (hNum : ∀ i : Fin (N q),
      (SpernerQPTightMaskOneRowRAM.slack q i).num.natAbs < B)
    (hDen : ∀ i : Fin (N q),
      (SpernerQPTightMaskOneRowRAM.slack q i).den < B)
    (hguard : 0 < q.D → 0 < q.C →
      ∀ i : Fin (N q),
      2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
        ((SpernerQPTightMaskOneRowRAM.slack q i).num.natAbs + 1) +
        3 < B) :
    ∀ i : Fin (N q),
    Spec B
      (fun σ => SpernerQPTightMaskBuildRAM.MaskBuildInvariant q σ ∧
        σ.vars "mask.i" = i.val)
      selectConcreteMaskBitTotal
      (fun _ τ => SpernerQPTightMaskBuildRAM.MaskBuildInvariant q τ ∧
        τ.vars "mask.i" = i.val ∧
        τ.vars "mask.bit" = SpernerQPTightMaskBuildRAM.maskBit q i.val)
      (maskCostTotal H M) := by
  have h1 : 1 < B := by omega
  have hcost : maskCostTotal H M =
      360 * (4 * H ^ 5).size + 144 * M.size + 1100 + 80 := by
    dsimp [maskCostTotal]
  rw [hcost]
  exact
    (SpernerQPTightMaskOneRowTotalRAM.selectMaskBitTotal_spec
      B (360 * (4 * H ^ 5).size + 144 * M.size + 1100)
      q SpernerQPConcreteRowSlackRAM.selectRowSlack
      h1 hDB hCB hNum hDen hguard (by
        intro i
        exact SpernerQPConcreteRowSlackRAM.selectRowSlack_spec
          B H M q i hH hn hρ hw hv hM₀ hxi hprice
          (hvalue i) (hb i) hRows h7 hRhsWord hWord))

theorem selectConcreteMaskBitTotal_frame :
    (∀ suffix ∈ Lax109476Proofs.RamCopy.suffixes,
      "fe.lp" ++ suffix ∉ selectConcreteMaskBitTotal.warrs) ∧
    "build.count" ∉ selectConcreteMaskBitTotal.wvars ∧
    selectConcreteMaskBitTotal.NoWrite := by
  constructor
  · intro suffix hs
    simp only [Lax109476Proofs.RamCopy.suffixes,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> decide
  constructor
  · decide
  · decide

end FairDivision.FE.SpernerQPConcreteMaskBitTotalRAM
