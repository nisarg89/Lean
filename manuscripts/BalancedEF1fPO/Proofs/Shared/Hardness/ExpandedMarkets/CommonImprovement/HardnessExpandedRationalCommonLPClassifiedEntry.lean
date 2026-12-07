import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPCodeBounds
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxClassifiedCoefficientRAM
import Mathlib.Tactic

/-!
# One exact rational common-gain LP flat entry

The shared FE literal/bank executor computes exactly the rational
common-LP datum selected by the fixed four-way classifier.  The
valuation and incumbent-utility bank is in range and height-bounded.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open FairDivision.FE
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization

/-- One valid classifier result produces the exact next flat
common-gain LP request datum. -/
theorem classifiedEntry_spec {A H : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (B : ℕ) (t : Fin (entryCount A))
    (hB : 6 < B)
    (hAB : A + 1 < B)
    (hBankB : A * A + A < B)
    (hHeightB : queryHeight A H < B)
    (hw : ∀ i g, Height (w i g) H)
    (hx : ∀ i g, Height (x i g) H) :
    let code := flatCode A t
    Spec B
      (fun σ =>
        Represents "fe.pareto.bank"
          (sourceBank w x) σ ∧
        σ.vars "fe.n" = A ∧
        σ.vars "fe.m" = A ∧
        σ.vars "fe.entry.kind" = code.kind ∧
        (code.kind = 3 →
          σ.vars "fe.bank.index" = code.bankIndex ∧
          σ.vars "fe.bank.negative" = code.negative))
      comparisonLaxClassifiedCoefficient
      (fun _ τ => FractionOutput
        ((flatProgramData (program w x))[t.val]'(by
          simpa [entryCount, flatProgramData_length] using t.isLt)) τ)
      100 := by
  dsimp only
  let code := flatCode A t
  have hbounds := flatCode_bounds w x t
  have hbankHeight := sourceBank_height w x hw hx
  have hbankLength := sourceBank_length w x
  have hvalue := flatCode_value w x t
  have hselector :=
    comparisonLaxClassifiedCoefficient_spec
      B (queryHeight A H) A A
      (sourceBank w x) code
      hB hHeightB (by omega) (by omega)
      hbounds.1
      (fun h => (hbounds.2 h).1)
      (fun h => (hbounds.2 h).2)
      (fun h => (hbounds.2 h).2.trans (hbankLength ▸ hBankB))
      hbankHeight
  simpa [code, hvalue] using hselector

end RationalCommonLP
end FairDivision.FE.Hardness
