import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPCodeBounds
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxClassifiedCoefficientRAM
import Mathlib.Tactic

/-!
# One exact rational correction-LP flat entry

Once the fixed classifier sets a four-way code, the shared FE
literal/bank selector computes exactly the datum at the current Lax
flat cursor.  This lemma is the rational arithmetic part of the
physical correction-LP producer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open FairDivision.FE
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization

/-- The generic classified executor returns the exact correction
program datum, using the bounded completed-matrix source bank. -/
theorem classifiedEntry_spec {n H K : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (B : ℕ) (t : Fin (entryCount n))
    (hB : 6 < B)
    (hnB : n + 1 < B)
    (hBankB : n * n + 1 < B)
    (hHeightB : queryHeight H K < B)
    (hY : ∀ i g, Height (Y i g) H)
    (hbudget : Height budget K) :
    let code := flatCode allowed t
    Spec B
      (fun σ =>
        Represents "fe.pareto.bank"
          (sourceBank Y budget) σ ∧
        σ.vars "fe.n" = n ∧
        σ.vars "fe.m" = n ∧
        σ.vars "fe.entry.kind" = code.kind ∧
        (code.kind = 3 →
          σ.vars "fe.bank.index" = code.bankIndex ∧
          σ.vars "fe.bank.negative" = code.negative))
      comparisonLaxClassifiedCoefficient
      (fun _ τ => FractionOutput
        ((flatProgramData
          (program allowed Y budget))[t.val]'(by
            simpa [entryCount,
              flatProgramData_length] using t.isLt)) τ)
      100 := by
  dsimp only
  let code := flatCode allowed t
  have hbounds := flatCode_bounds
    allowed Y budget t
  have hbankHeight := sourceBank_height
    Y budget hY hbudget
  have hbankLength := sourceBank_length Y budget
  have hvalue := flatCode_value allowed Y budget t
  have hselector :=
    comparisonLaxClassifiedCoefficient_spec
      B (queryHeight H K) n n
      (sourceBank Y budget) code
      hB hHeightB (by omega) (by omega)
      hbounds.1
      (fun h => (hbounds.2 h).1)
      (fun h => (hbounds.2 h).2)
      (fun h => (hbounds.2 h).2.trans (by rw [hbankLength]; exact hBankB))
      hbankHeight
  simpa [code, hvalue] using hselector

end SupportCorrectionLP
end FairDivision.FE.Hardness
