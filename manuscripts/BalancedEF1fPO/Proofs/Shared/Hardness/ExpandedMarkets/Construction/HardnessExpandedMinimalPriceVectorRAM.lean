import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedMinimalPriceScanRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryScalarArrayRAM
import Lax109476Proofs.RamCopy
import Lax109476Proofs.RamCenterUpdate
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Calculate the complete minimal supporting-price vector

The outer physical good loop invokes the shared inner maximum scan,
then stores its exact reduced rational in the corresponding price
coordinate. This is the finite maximum prescribed by the manuscript.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MinimalPriceVectorRAM

open FairDivision.FE.ComparisonRecipientScoreBankScanRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RationalArithmeticBounds

/-- Exact partially filled vector in physical good order. -/
def Invariant {A : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℚ) (α ξ : Fin A → ℚ) (σ : Env) : Prop :=
  Represents "recipient.scores" (scoreBank w α ξ) σ ∧
  Represents "fe.common.price"
    (Lax109476Proofs.RamCenterUpdate.filled
      (RationalCommonLP.minimalPriceRat hA w α ξ)
      (σ.vars "fe.common.good")) σ ∧
  σ.vars "fe.common.good" ≤ A ∧ σ.vars "fe.a" = A

/-- The scalar accumulator is transferred using the imported exact
scalar and rational-array operations. -/
def priceStep : Com :=
  .seq MinimalPriceScanRAM.scanOnePriceRAM
    (.seq (RecoveryScalarArrayRAM.scalarToResult "res.max")
      (.seq (.assign "vec.i" (.var "fe.common.good"))
        (.seq (storeReduced "fe.common.price")
          (.assign "fe.common.good"
            (.add (.var "fe.common.good") (.lit 1))))))

def priceLoop : Com :=
  .seq (.assign "fe.common.good" (.lit 0))
    (.while (.lt (.var "fe.common.good") (.var "fe.a")) priceStep)

def program : Com :=
  .seq (.assign "vec.n" (.var "fe.a"))
    (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray "fe.common.price")
      priceLoop)

def priceStepCost (A : ℕ) : ℕ := MinimalPriceScanRAM.scanOnePriceCost A + 25

def programCost (A : ℕ) : ℕ :=
  2 + (33 * A + 18) + ((priceStepCost A + 4) * A + 6)

/-- One good gets its exact minimal nonnegative supporting price. -/
theorem priceStep_spec {A H : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℚ) (α ξ : Fin A → ℚ)
    (B : ℕ) (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hα : ∀ i, Height (α i) H) (hξ : ∀ i, Height (ξ i) H)
    (hDim : A * A + A + 1 < B)
    (hArithmetic : 2 * (2 * H ^ 3) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Invariant hA w α ξ σ ∧ σ.vars "fe.common.good" < A)
      priceStep
      (fun σ τ => Invariant hA w α ξ τ ∧
        τ.vars "fe.common.good" = σ.vars "fe.common.good" + 1)
      (priceStepCost A) := by
  have hB : 1 < B := by nlinarith
  have hHeightB : 2 * H ^ 3 < B := by nlinarith
  intro σ ⟨⟨hScores, hPrefix, hGood, hSize⟩, hLt⟩
  let g : Fin A := ⟨σ.vars "fe.common.good", hLt⟩
  let p := RationalCommonLP.minimalPriceRat hA w α ξ
  have hPriceHeight : Height (p g) (2 * H ^ 3) := by
    simpa only [p, MinimalPricePrefix.done hA w α ξ g] using
      MinimalPricePrefix.height w α ξ g A hH hw hα hξ
  obtain ⟨υ, hScan, hPrice, hArrays, hAυ, hGoodυ⟩ :=
    (MinimalPriceScanRAM.scanOnePriceRAM_spec hA w α ξ g B
      hH hw hα hξ hDim hArithmetic)
      σ ⟨hScores, hSize, rfl⟩
  obtain ⟨ξσ, hResult, hFraction⟩ :=
    (RecoveryScalarArrayRAM.scalarToResult_spec "res.max" (p g) B (2 * H ^ 3)
      hB hHeightB hPriceHeight (by
        simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes])) υ hPrice
  have hGoodξ : ξσ.vars "fe.common.good" = g.val :=
    (hResult.frame_var _ (by decide)).trans hGoodυ
  let ρ := ξσ.setVar "vec.i" g.val
  have hIndex : Run B (.assign "vec.i" (.var "fe.common.good")) ξσ ρ 2 := by
    simpa [ρ, Expr.size, hGoodξ] using Run.assign
      (evalB_var (B := B) (σ := ξσ) (x := "fe.common.good")
        (by rw [hGoodξ]; have := g.isLt; omega))
  have hPrefixρ : Represents "fe.common.price"
      (Lax109476Proofs.RamCenterUpdate.filled p g.val) ρ := by
    have hResultArrays : ξσ.arrs = υ.arrs := hResult.frame_arrs_eqOn (by decide)
    change Represents "fe.common.price" (Lax109476Proofs.RamCenterUpdate.filled p g.val) σ at hPrefix
    simpa only [Represents, ρ, Env.setVar, hResultArrays, hArrays] using hPrefix
  obtain ⟨η, hStore, hStored⟩ :=
    (storeReduced_spec B "fe.common.price"
      (Lax109476Proofs.RamCenterUpdate.filled p g.val) (p g) g.val
      (by simp [Lax109476Proofs.RamCenterUpdate.filled]) hB
      (by have := g.isLt; omega)
      (hPriceHeight.1.trans_lt hHeightB) (hPriceHeight.2.trans_lt hHeightB))
      ρ ⟨hPrefixρ, by simp [ρ], by
        simpa [ρ, Lax109476Proofs.RamRational.FractionOutput, Env.setVar] using hFraction⟩
  have hGoodη : η.vars "fe.common.good" = g.val :=
    ((hIndex.seq hStore).frame_var _ (by decide)).trans hGoodξ
  let τ := η.setVar "fe.common.good" (g.val + 1)
  have hInc : Run B
      (.assign "fe.common.good" (.add (.var "fe.common.good") (.lit 1))) η τ 4 := by
    have hNextB : g.val + 1 < B := by
      have := g.isLt
      omega
    have eGood : (Expr.var "fe.common.good").evalB B η = some g.val := by
      simpa only [hGoodη] using
        evalB_var (B := B) (σ := η) (x := "fe.common.good") (by rw [hGoodη]; omega)
    have eNext : (Expr.add (.var "fe.common.good") (.lit 1)).evalB B η = some (g.val + 1) := by
      exact evalB_bin eGood (evalB_lit hB) hNextB
    simpa [τ, Expr.size] using Run.assign eNext
  have hRun : Run B priceStep σ τ (priceStepCost A) := by
    simpa [priceStep, priceStepCost, Nat.add_assoc] using
      hScan.seq (hResult.seq (hIndex.seq (hStore.seq hInc)))
  have hNext : Represents "fe.common.price"
      (Lax109476Proofs.RamCenterUpdate.filled p (g.val + 1)) η := by
    rw [← Lax109476Proofs.RamCenterUpdate.filled_step]
    simpa using hStored
  refine ⟨τ, hRun, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold Represents
    rw [hRun.frame_arr ("recipient.scores" ++ ".s") (by decide),
      hRun.frame_arr ("recipient.scores" ++ ".n") (by decide),
      hRun.frame_arr ("recipient.scores" ++ ".d") (by decide)]
    exact hScores
  · simpa [τ, Represents, p] using hNext
  · simpa [τ] using g.isLt
  · exact (hRun.frame_var _ (by decide)).trans hSize
  · simp [τ, g]

/-- Complete minimal-price vector from the existing exact score bank. -/
theorem program_spec {A H : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℚ) (α ξ : Fin A → ℚ)
    (B : ℕ) (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hα : ∀ i, Height (α i) H) (hξ : ∀ i, Height (ξ i) H)
    (hDim : A * A + A + 1 < B)
    (hArithmetic : 2 * (2 * H ^ 3) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Represents "recipient.scores" (scoreBank w α ξ) σ ∧
        (σ.arrs "fe.common.price.s").length = A ∧
        (σ.arrs "fe.common.price.n").length = A ∧
        (σ.arrs "fe.common.price.d").length = A ∧ σ.vars "fe.a" = A)
      program
      (fun _ τ => Represents "fe.common.price"
          (List.ofFn (RationalCommonLP.minimalPriceRat hA w α ξ)) τ ∧
        Represents "recipient.scores" (scoreBank w α ξ) τ ∧
        τ.vars "fe.a" = A)
      (programCost A) := by
  have hB : 1 < B := by nlinarith
  have hLoop := Spec.forRangeZero "fe.common.good" "fe.a"
    (Invariant hA w α ξ) A (priceStepCost A) (by omega)
    (fun _ h => h.2.2.1) (fun _ h => h.2.2.2)
    (priceStep_spec hA w α ξ B hH hw hα hξ hDim hArithmetic)
  have hZero := Lax109476Proofs.RamFrame.spec_with_write_frame ["fe.a"]
    (Lax109476Proofs.RamZeroArray.zeroRationalArray_spec
      B A "fe.common.price" (by omega) hB)
    (by intro a ha; simp at ha; subst a; decide)
  intro σ hσ
  unfold programCost
  run_vcg [hZero, hLoop]
  all_goals clear hZero hLoop
  all_goals simp_all [program, programCost, priceLoop, Invariant,
    Lax109476Proofs.RamFrame.FieldsAgree, Represents,
    Lax109476Proofs.RamCenterUpdate.filled_zero,
    Lax109476Proofs.RamCenterUpdate.filled_done]
  all_goals first | omega | aesop

end MinimalPriceVectorRAM
end FairDivision.FE.Hardness
