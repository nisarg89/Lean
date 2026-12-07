import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPValue
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPUtilityRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Words.SpernerRationalBundleExtremaRAM
import ArithmeticPrograms.Rational.RationalMaximumPrefix
import Lax109476Proofs.RamScalarCopy
import Lax109476Proofs.RamScalarFrame
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# Calculate the manuscript's largest expenditure exactly

For each copied buyer, the imported row-dot-product routine calculates
its expenditure. The shared rational maximum update retains the
largest value. The final scalar supplies the denominator of the
manuscript's price normalization.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace FairDivision.FE.Hardness
namespace MaximumSpendingRAM

open FairDivision.Optimization
open FairDivision.FE
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds

/-- The maximum includes zero, the initial physical accumulator value. -/
def maximumSpendingRat {A : ℕ}
    (p : Fin A → ℚ) (x : Fin A → Fin A → ℚ) : ℚ :=
  RationalMaximumPrefix.value (RationalCommonLP.spendingRat p x) A

/-- Identify the calculated value with any nonnegative largest
expenditure witness already used by the manuscript's argument. -/
theorem maximumSpendingRat_eq_of_maximizer {A : ℕ}
    (p : Fin A → ℚ) (x : Fin A → Fin A → ℚ)
    (b : ℚ) (j : Fin A) (hb : 0 ≤ b)
    (hUpper : ∀ i, RationalCommonLP.spendingRat p x i ≤ b)
    (hAt : RationalCommonLP.spendingRat p x j = b) :
    maximumSpendingRat p x = b := by
  unfold maximumSpendingRat RationalMaximumPrefix.value
  apply le_antisymm
  · exact (Finset.fold_max_le _).mpr ⟨hb, fun i _ => hUpper i⟩
  · apply (Finset.le_fold_max _).mpr
    exact Or.inr ⟨j, by simp, hAt.ge⟩

/-- The existing dot-product height covers every row expenditure. -/
theorem spending_height {A H : ℕ}
    (p : Fin A → ℚ) (x : Fin A → Fin A → ℚ)
    (hH : 1 ≤ H) (hp : ∀ g, Height (p g) H)
    (hx : ∀ i g, Height (x i g) H) (i : Fin A) :
    Height (RationalCommonLP.spendingRat p x i) (cap A H) := by
  have h := prefix_height (List.ofFn (x i)) (List.ofFn p)
    A H A hH (by simp) (by simp) le_rfl
    (by intro q hq; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hq; exact hx i g)
    (by intro q hq; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hq; exact hp g)
  simpa [prefix_ofFn, RationalCommonLP.spendingRat] using h

theorem maximumSpending_height {A H : ℕ}
    (p : Fin A → ℚ) (x : Fin A → Fin A → ℚ)
    (hH : 1 ≤ H) (hp : ∀ g, Height (p g) H)
    (hx : ∀ i g, Height (x i g) H) :
    Height (maximumSpendingRat p x) (cap A H) :=
  RationalMaximumPrefix.height _ A
    (hH.trans (cap_ge A H hH).2) (spending_height p x hH hp hx)

/-- Exact maximum prefix together with its immutable source arrays. -/
def Invariant {A : ℕ} (p : Fin A → ℚ)
    (x : Fin A → Fin A → ℚ) (σ : Env) : Prop :=
  MatrixRows "fe.recovery.x" x σ ∧
  Represents "fe.common.price" (List.ofFn p) σ ∧
  Value "res.max"
    (RationalMaximumPrefix.value (RationalCommonLP.spendingRat p x)
      (σ.vars "fe.common.buyer")) σ ∧
  σ.vars "fe.common.buyer" ≤ A ∧ σ.vars "fe.a" = A

/-- One exact row expenditure followed by one existing maximum update. -/
def body : Com :=
  .seq (.assign "vec.n" (.var "fe.a"))
    (.seq (.assign "row.base"
      (.mul (.var "fe.common.buyer") (.var "fe.a")))
      (.seq (rowDotProduct "fe.recovery.x" "fe.common.price")
        (.seq RationalCommonLP.utilityDotToResult
          (.seq resultToRight
            (.seq SpernerRationalBundleExtremaRAM.updateMaximum
              (.assign "fe.common.buyer"
                (.add (.var "fe.common.buyer") (.lit 1))))))))

def bodyCost (A H : ℕ) : ℕ :=
  6 + ((144 * (cap A H).size + 216 + 4) * A + 12) + 6 + 6 + 72 + 4

/-- One copied buyer extends the exact maximum-expenditure prefix. -/
theorem body_spec {A H : ℕ}
    (p : Fin A → ℚ) (x : Fin A → Fin A → ℚ)
    (B : ℕ) (hH : 1 ≤ H) (hp : ∀ g, Height (p g) H)
    (hx : ∀ i g, Height (x i g) H)
    (hDim : A * A + A + 1 < B)
    (hArithmetic : 2 * (cap A H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Invariant p x σ ∧ σ.vars "fe.common.buyer" < A)
      body
      (fun σ τ => Invariant p x τ ∧
        τ.vars "fe.common.buyer" = σ.vars "fe.common.buyer" + 1)
      (bodyCost A H) := by
  have hB : 1 < B := by nlinarith
  have hCapB : cap A H < B := by nlinarith
  intro σ ⟨hInvariant, hLt⟩
  let i : Fin A := ⟨σ.vars "fe.common.buyer", hLt⟩
  have hSpend := spending_height p x hH hp hx i
  have hMaximum := RationalMaximumPrefix.height
    (RationalCommonLP.spendingRat p x) i.val
    (hH.trans (cap_ge A H hH).2) (spending_height p x hH hp hx)
  have hBase : i.val * A + A < B := by nlinarith [i.isLt]
  have hDot := spec_with_fields ["fe.a", "fe.common.buyer", "res.max.s",
      "res.max.n", "res.max.d"]
    (rowDotProduct_spec B (i.val * A) A H
      "fe.recovery.x" "fe.common.price" (List.ofFn (x i)) (List.ofFn p)
      (by simp) (by simp) hH
      (by intro q hq; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hq; exact hx i g)
      (by intro q hq; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hq; exact hp g)
      hBase hArithmetic)
    (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)
  have hResult := spec_with_fields ["fe.a", "fe.common.buyer", "res.max.s",
      "res.max.n", "res.max.d"]
    (RationalCommonLP.utilityDotToResult_spec
      (RationalCommonLP.spendingRat p x i) B (cap A H) hB hCapB hSpend)
    (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)
  have hRight := spec_with_fields ["fe.a", "fe.common.buyer", "res.max.s",
      "res.max.n", "res.max.d"]
    (resultToRight_spec B (RationalCommonLP.spendingRat p x i) hB
      (hSpend.1.trans_lt hCapB) (hSpend.2.trans_lt hCapB))
    (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)
  have hMax := spec_with_fields ["fe.a", "fe.common.buyer"]
    (SpernerRationalBundleExtremaRAM.updateMaximum_spec B (cap A H)
      (RationalMaximumPrefix.value (RationalCommonLP.spendingRat p x) i.val)
      (RationalCommonLP.spendingRat p x i) hArithmetic hMaximum hSpend)
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> decide)
    (by decide)
  have hNext := RationalMaximumPrefix.succ
    (RationalCommonLP.spendingRat p x) i.val i.isLt
  obtain ⟨hRows, hPrices, hValue, _, hCount⟩ := hInvariant
  have hCountB : A < B := (Nat.le_add_left A (A * A)).trans_lt
    ((Nat.lt_succ_self _).trans hDim)
  have hiB : i.val < B := i.isLt.trans hCountB
  have hBaseB : i.val * A < B := (Nat.le_add_right _ _).trans_lt hBase
  let σ₁ := σ.setVar "vec.n" A
  let σ₂ := σ₁.setVar "row.base" (i.val * A)
  have hSetup₁ : Run B (.assign "vec.n" (.var "fe.a")) σ σ₁ 2 := by
    exact Run.assign (show (Expr.var "fe.a").evalB B σ = some A by
      simpa only [hCount] using
        (evalB_var (B := B) (σ := σ) (x := "fe.a") (by rw [hCount]; exact hCountB)))
  have hSetup₂ : Run B (.assign "row.base" (.mul (.var "fe.common.buyer") (.var "fe.a")))
      σ₁ σ₂ 4 := by
    apply Run.assign
    apply evalB_bin (op := .mul)
    · exact evalB_var (by simpa [σ₁, i] using hiB)
    · simpa [σ₁, hCount] using
        (evalB_var (B := B) (σ := σ₁) (x := "fe.a") (by simpa [σ₁, hCount] using hCountB))
    · exact hBaseB
  obtain ⟨σ₃, hRunDot, hDotValue, fDot, hArrDot⟩ := hDot σ₂
    ⟨hRows i, hPrices, by simp [σ₂], by simp [σ₂, σ₁]⟩
  have hDotSpending : DotOutput (RationalCommonLP.spendingRat p x i) σ₃ := by
    simpa only [prefix_ofFn, RationalCommonLP.spendingRat] using hDotValue.1
  obtain ⟨σ₄, hRunResult, hOutput, fResult, hArrResult⟩ := hResult σ₃ hDotSpending
  obtain ⟨σ₅, hRunRight, hRightValue, fRight, hArrRight⟩ := hRight σ₄ hOutput
  have beforeMax (a : String)
      (ha : a ∈ ["fe.a", "fe.common.buyer", "res.max.s", "res.max.n", "res.max.d"]) :
      σ₅.vars a = σ₂.vars a :=
    (fRight a ha).trans ((fResult a ha).trans (fDot a ha))
  have hMaxBefore : Value "res.max"
      (RationalMaximumPrefix.value (RationalCommonLP.spendingRat p x) i.val) σ₅ := by
    simpa only [Value, String.reduceAppend, beforeMax "res.max.s" (by decide),
      beforeMax "res.max.n" (by decide), beforeMax "res.max.d" (by decide), σ₂, σ₁, vars_setVar,
      if_neg (by decide : "res.max.s" ≠ "row.base"),
      if_neg (by decide : "res.max.n" ≠ "row.base"),
      if_neg (by decide : "res.max.d" ≠ "row.base"),
      if_neg (by decide : "res.max.s" ≠ "vec.n"),
      if_neg (by decide : "res.max.n" ≠ "vec.n"),
      if_neg (by decide : "res.max.d" ≠ "vec.n")] using hValue
  obtain ⟨σ₆, hRunMax, hMaxValue, fMax, hArrMax⟩ := hMax σ₅ ⟨hMaxBefore, hRightValue⟩
  have hAt : σ₆.vars "fe.common.buyer" = i.val := by
    rw [fMax "fe.common.buyer" (by decide), beforeMax "fe.common.buyer" (by decide)]
    simp [σ₂, σ₁, i]
  have hCountLast : σ₆.vars "fe.a" = A := by
    rw [fMax "fe.a" (by decide), beforeMax "fe.a" (by decide)]
    simp [σ₂, σ₁, hCount]
  have hArrs : σ₆.arrs = σ.arrs :=
    hArrMax.trans (hArrRight.trans (hArrResult.trans hArrDot))
  have hNextB : i.val + 1 < B := (Nat.succ_le_of_lt i.isLt).trans_lt hCountB
  let τ := σ₆.setVar "fe.common.buyer" (i.val + 1)
  have hBump : Run B (.assign "fe.common.buyer" (.add (.var "fe.common.buyer") (.lit 1)))
      σ₆ τ 4 := by
    apply Run.assign
    exact evalB_bin (op := .add)
      (by simpa [hAt] using
        (evalB_var (B := B) (σ := σ₆) (x := "fe.common.buyer") (by rw [hAt]; exact hiB)))
      (evalB_lit hB) hNextB
  refine ⟨τ, ?_, ⟨?_, ?_, ?_, by simp [τ, Nat.succ_le_of_lt i.isLt], by simp [τ, hCountLast]⟩,
    by simp [τ, i]⟩
  · have hSetupCost (k : ℕ) : 2 + (4 + k) = 6 + k := by omega
    simpa only [body, bodyCost, Nat.add_assoc, hSetupCost] using
      hSetup₁.seq (hSetup₂.seq (hRunDot.seq (hRunResult.seq (hRunRight.seq (hRunMax.seq hBump)))))
  · simpa only [MatrixRows, Slice, τ, arrs_setVar, hArrs] using hRows
  · simpa only [Represents, τ, arrs_setVar, hArrs] using hPrices
  · have hh : RationalMaximumPrefix.value (RationalCommonLP.spendingRat p x) (i.val + 1) =
        max (RationalMaximumPrefix.value (RationalCommonLP.spendingRat p x) i.val)
          (RationalCommonLP.spendingRat p x i) := hNext
    have hAdvance : τ.vars "fe.common.buyer" = i.val + 1 := by simp [τ]
    rw [hAdvance, hh]
    simpa only [τ, Value, String.reduceAppend, vars_setVar,
      if_neg (by decide : "res.max.s" ≠ "fe.common.buyer"),
      if_neg (by decide : "res.max.n" ≠ "fe.common.buyer"),
      if_neg (by decide : "res.max.d" ≠ "fe.common.buyer")] using hMaxValue

/-- A zero-initialized maximum scan and a final exact scalar save. -/
def program : Com :=
  .seq (.assign "res.max.s" (.lit 0))
    (.seq (.assign "res.max.n" (.lit 0))
      (.seq (.assign "res.max.d" (.lit 1))
        (.seq (.seq (.assign "fe.common.buyer" (.lit 0))
          (.while (.lt (.var "fe.common.buyer") (.var "fe.a")) body))
          (Lax109476Proofs.RamScalarCopy.copy "res.max" "fe.common.bmax"))))

def programCost (A H : ℕ) : ℕ := 6 + ((bodyCost A H + 4) * A + 6) + 6

/-- The stored normalization denominator is calculated from the actual
price and allocation arrays, without a supplied maximizer or maximum. -/
theorem program_spec {A H : ℕ}
    (p : Fin A → ℚ) (x : Fin A → Fin A → ℚ)
    (B : ℕ) (hH : 1 ≤ H) (hp : ∀ g, Height (p g) H)
    (hx : ∀ i g, Height (x i g) H)
    (hDim : A * A + A + 1 < B)
    (hArithmetic : 2 * (cap A H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => MatrixRows "fe.recovery.x" x σ ∧
        Represents "fe.common.price" (List.ofFn p) σ ∧ σ.vars "fe.a" = A)
      program
      (fun σ τ => Value "fe.common.bmax" (maximumSpendingRat p x) τ ∧
        τ.arrs = σ.arrs ∧ τ.vars "fe.a" = A)
      (programCost A H) := by
  have hB : 1 < B := by nlinarith
  have hCapB : cap A H < B := by nlinarith
  have hLoop := Spec.forRangeZero "fe.common.buyer" "fe.a"
    (Invariant p x) A (bodyCost A H) (by omega)
    (fun _ h => h.2.2.2.1) (fun _ h => h.2.2.2.2)
    (body_spec p x B hH hp hx hDim hArithmetic)
  have hLoopFramed := spec_with_fields ["fe.a"] hLoop
    (by intro a ha; simp at ha; subst a; decide) (by decide)
  have hMaxHeight := maximumSpending_height p x hH hp hx
  have hSave := spec_with_fields ["fe.a"]
    (Lax109476Proofs.RamScalarCopy.copy_spec B "res.max" "fe.common.bmax"
      (maximumSpendingRat p x) hB
      (hMaxHeight.1.trans_lt hCapB) (hMaxHeight.2.trans_lt hCapB) (by
        simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]))
    (by intro a ha; simp at ha; subst a; decide) (by decide)
  intro σ hσ
  unfold programCost
  run_vcg [hLoopFramed, hSave]
  all_goals clear hLoop hLoopFramed hSave
  all_goals simp_all [program, programCost, maximumSpendingRat, Invariant,
    RationalMaximumPrefix.zero, FieldsAgree, Value,
    Lax109476Proofs.RamRational.fractionValue]
  all_goals first | omega | aesop

end MaximumSpendingRAM
end FairDivision.FE.Hardness
