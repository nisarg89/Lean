import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedMinimalPricePrefix
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxRecipientScoreBankRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Words.SpernerRationalBundleExtremaRAM
import Lax109476Proofs.RamFrame
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Physical maximum scan for one minimal supporting price

The exact score bank is item-major. A fixed loop reads each agent's
score for the selected good, updating a zero-initialized rational
maximum with the existing bundle-extremum command. Its terminal value
is the manuscript's minimal nonnegative supporting price.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MinimalPriceScanRAM

open FairDivision.FE
open FairDivision.FE.ComparisonRecipientScoreBankScanRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds

/-- The source score bank and public dimensions are immutable. -/
def Invariant {A : ℕ} (w : Fin A → Fin A → ℚ)
    (α ξ : Fin A → ℚ) (g : Fin A) (σ : Env) : Prop :=
  Represents "recipient.scores" (scoreBank w α ξ) σ ∧
  Value "res.max" (MinimalPricePrefix.value w α ξ g
    (σ.vars "fe.common.buyer")) σ ∧
  σ.vars "fe.common.buyer" ≤ A ∧ σ.vars "fe.a" = A ∧
  σ.vars "fe.common.good" = g.val

/-- One indexed read and one exact maximum update. -/
def scanBody : Com :=
  .seq (.assign "vec.i"
    (.add (.mul (.var "fe.common.good") (.var "fe.a"))
      (.var "fe.common.buyer")))
    (.seq (loadRight "recipient.scores")
      (.seq SpernerRationalBundleExtremaRAM.updateMaximum
        (.assign "fe.common.buyer"
          (.add (.var "fe.common.buyer") (.lit 1)))))

/-- Start the maximum at the nonnegative price floor, namely zero. -/
def scanOnePriceRAM : Com :=
  .seq (.assign "res.max.s" (.lit 0))
    (.seq (.assign "res.max.n" (.lit 0))
      (.seq (.assign "res.max.d" (.lit 1))
        (.seq (.assign "fe.common.buyer" (.lit 0))
          (.while (.lt (.var "fe.common.buyer") (.var "fe.a")) scanBody))))

def scanOnePriceCost (A : ℕ) : ℕ := 6 + ((91 + 4) * A + 6)

private theorem represents_of_arrays {a : String} {xs : List ℚ} {s t : Env}
    (dst : String) (v : ℕ) (e : t.arrs = s.arrs) (h : Represents a xs s) :
    Represents a xs (t.setVar dst v) := by
  simpa only [Represents,Env.setVar,e] using h

set_option maxHeartbeats 2400000 in
/-- Every intermediate maximum is a literal score or zero. -/
theorem scanBody_spec {A H : ℕ}
    (w : Fin A → Fin A → ℚ) (α ξ : Fin A → ℚ) (g : Fin A)
    (B : ℕ) (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hα : ∀ i, Height (α i) H) (hξ : ∀ i, Height (ξ i) H)
    (hDim : A * A + A + 1 < B)
    (hArithmetic : 2 * (2 * H ^ 3) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Invariant w α ξ g σ ∧ σ.vars "fe.common.buyer" < A)
      scanBody
      (fun σ τ => Invariant w α ξ g τ ∧
        τ.vars "fe.common.buyer" = σ.vars "fe.common.buyer" + 1) 91 := by
  have hB : 1 < B := by nlinarith
  have hScoreB : 2 * H ^ 3 < B := by nlinarith
  intro σ ⟨hInvariant, hLt⟩
  let i : Fin A := ⟨σ.vars "fe.common.buyer", hLt⟩
  have hIndex : g.val * A + i.val < A * A := by
    nlinarith [g.isLt, i.isLt]
  have hIndexB : g.val * A + i.val < B := by omega
  have hScore := comparisonFaceAdjustedScore_height
    w α ξ g i H (hw i g) (hα i) (hξ i)
  have hPrefix := MinimalPricePrefix.height w α ξ g i.val hH hw hα hξ
  have hRead := (loadRight_spec B "recipient.scores" (scoreBank w α ξ)
    (g.val * A + i.val) (by simpa [scoreBank_length] using hIndex)
    hB hIndexB
    (by simpa [scoreBank_get] using hScore.1.trans_lt hScoreB)
    (by simpa [scoreBank_get] using hScore.2.trans_lt hScoreB)).post
    (by
      intro ρ τ _ hRight
      exact rightValue_of_output _ τ (by simpa [scoreBank_get] using hRight))
  have hReadFramed := spec_with_fields
    ["res.max.s", "res.max.n", "res.max.d",
      "fe.common.buyer", "fe.common.good", "fe.a"] hRead
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)
  have hMaximum := spec_with_fields
    ["fe.common.buyer", "fe.common.good", "fe.a"]
    (SpernerRationalBundleExtremaRAM.updateMaximum_spec B (2 * H ^ 3)
      (MinimalPricePrefix.value w α ξ g i.val)
      (comparisonFaceAdjustedScore w α ξ g i) hArithmetic hPrefix hScore)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide)
    (by decide)
  have hSuccessor := MinimalPricePrefix.succ w α ξ g i.val i.isLt
  run_vcg [hReadFramed, hMaximum]
  all_goals clear hRead hReadFramed hMaximum
  all_goals simp_all [scanBody, Invariant, i, FieldsAgree, Value,
    RightValue, comparisonFaceAdjustedScore, Bop.apply_add, Bop.apply_mul]
  all_goals first | omega | nlinarith |
    exact represents_of_arrays (s := σ) _ _ (by assumption) (by assumption) |
    aesop
  all_goals apply represents_of_arrays (s := σ)
  all_goals assumption

/-- This complete physical inner loop returns exactly the paper's
minimal supporting price for the selected good. -/
theorem scanOnePriceRAM_spec {A H : ℕ}
    (hA : 0 < A)
    (w : Fin A → Fin A → ℚ) (α ξ : Fin A → ℚ) (g : Fin A)
    (B : ℕ) (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hα : ∀ i, Height (α i) H) (hξ : ∀ i, Height (ξ i) H)
    (hDim : A * A + A + 1 < B)
    (hArithmetic : 2 * (2 * H ^ 3) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Represents "recipient.scores" (scoreBank w α ξ) σ ∧
        σ.vars "fe.a" = A ∧ σ.vars "fe.common.good" = g.val)
      scanOnePriceRAM
      (fun σ τ => Value "res.max"
          (RationalCommonLP.minimalPriceRat hA w α ξ g) τ ∧
        τ.arrs = σ.arrs ∧ τ.vars "fe.a" = A ∧
        τ.vars "fe.common.good" = g.val)
      (scanOnePriceCost A) := by
  have hB : 1 < B := by nlinarith
  have hLoop := Spec.forRangeZero "fe.common.buyer" "fe.a"
    (Invariant w α ξ g) A 91 (by omega)
    (fun _ h => h.2.2.1) (fun _ h => h.2.2.2.1)
    (scanBody_spec w α ξ g B hH hw hα hξ hDim hArithmetic)
  have hLoopFramed := spec_with_fields ["fe.common.good", "fe.a"] hLoop
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide)
    (by decide)
  have complete := MinimalPricePrefix.done hA w α ξ g
  intro σ hσ
  unfold scanOnePriceCost
  run_vcg [hLoopFramed]
  all_goals clear hLoop hLoopFramed
  all_goals simp_all [scanOnePriceRAM, scanOnePriceCost,
    Invariant, MinimalPricePrefix.zero, FieldsAgree, Value,
    complete, Lax109476Proofs.RamRational.fractionValue]
  all_goals first | omega | aesop

end MinimalPriceScanRAM
end FairDivision.FE.Hardness
