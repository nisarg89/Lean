import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPCodeBounds
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxClassifiedCoefficientRAM
import Mathlib.Tactic

/-!
# One exact rational source-column LP flat entry

The shared literal/bank executor reads the prepared source bank and
returns the exact rational datum selected by the column-LP classifier.
This is the arithmetic leaf of the physical first-LP request writer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open FairDivision.FE
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization

/-- A valid physical descriptor produces the exact next source-column
LP request datum. -/
theorem classifiedEntry_spec
    {n HY HQ HM : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (B : ℕ) (t : Fin (entryCount n))
    (hB : 6 < B)
    (hnB : n + 1 < B)
    (hBankB : n * n + n + n + 1 < B)
    (hHeightB :
      queryHeight HY HQ
        (priceCapHeight q HY HQ HM)
        (budgetHeight q HY) < B)
    (hY : ∀ i g, Height (Y i g) HY)
    (hq : ∀ g, Height (q g) HQ)
    (hM : Height M HM) :
    let code := flatCode allowed t
    Spec B
      (fun σ =>
        Represents "fe.pareto.bank"
          (sourceBank Y q M) σ ∧
        σ.vars "fe.n" = n ∧
        σ.vars "fe.m" = n ∧
        σ.vars "fe.entry.kind" = code.kind ∧
        (code.kind = 3 →
          σ.vars "fe.bank.index" = code.bankIndex ∧
          σ.vars "fe.bank.negative" = code.negative))
      comparisonLaxClassifiedCoefficient
      (fun _ τ => FractionOutput
        ((flatProgramData
          (program allowed Y q M))[t.val]'(by
            simpa [entryCount,
              flatProgramData_length] using t.isLt)) τ)
      100 := by
  dsimp only
  let code := flatCode allowed t
  have hbounds := flatCode_bounds
    allowed Y q M t
  have hbankHeight := sourceBank_height
    Y q M hY hq hM
  have hbankLength := sourceBank_length Y q M
  have hvalue := flatCode_value allowed Y q M t
  have hselector :=
    comparisonLaxClassifiedCoefficient_spec
      B
      (queryHeight HY HQ
        (priceCapHeight q HY HQ HM)
        (budgetHeight q HY))
      n n (sourceBank Y q M) code
      hB hHeightB (by omega) (by omega)
      hbounds.1
      (fun h => (hbounds.2 h).1)
      (fun h => (hbounds.2 h).2)
      (fun h => (hbounds.2 h).2.trans (by rw [hbankLength]; exact hBankB))
      hbankHeight
  simpa [code, hvalue] using hselector

end SourceColumnLP
end FairDivision.FE.Hardness
