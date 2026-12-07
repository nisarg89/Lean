import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedMinimalPriceVectorRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonDualSlicesRAM
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxRecipientScoreBankRAM
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Lax109476Proofs.RamCopy
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Minimal supporting prices from the actual copied-market dual arrays

The common-gain answer provides welfare weights and row potentials.
This adapter copies the immutable valuation and dual arrays to the
shared score routine's ports, computes every adjusted score with that
routine, and applies the manuscript's zero-initialized maximum scan.
Section 4 and Section 5 thus share the same exact product/subtraction
implementation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MinimalPriceFromDualRAM

open FairDivision.FE
open FairDivision.FE.ComparisonRecipientScoreBankRAM
open FairDivision.FE.ComparisonRecipientScoreBankScanRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization (run_array_length)

/-- All arithmetic limits refer to existing score and comparison routines. -/
structure WordBounds (A H B : ℕ) : Prop where
  dimensions : A * A + A + 1 < B
  product : H * H < B
  multiply : 2 * H ^ 2 + 3 < B
  subtract : 2 * (H * H) ^ 2 + 3 < B
  maximum : 2 * (2 * H ^ 3) ^ 2 + 3 < B

/-- The manuscript matrix order and the shared arithmetic library's
matrix order are the same row-major list. -/
theorem flat_eq_flatten {A : ℕ} (w : Fin A → Fin A → ℚ) :
    RationalMatrixRows.flat w = Lax109476Proofs.RamMatrixStorage.flatten w := by
  exact RationalMatrixRows.flat_eq_flatten w

/-- Physical copies prepare the already written score-bank routine. -/
def prepareScoreSourceRAM : Com :=
  .seq (.assign "vec.n" (.var "fe.a2"))
    (.seq (Lax109476Proofs.RamCopy.copyRationalArray
      "fe.recovery.w" "recipient.values")
      (.seq (.assign "vec.n" (.var "fe.a"))
        (.seq (Lax109476Proofs.RamCopy.copyRationalArray
          "fe.common.alpha" "recipient.beta")
          (.seq (Lax109476Proofs.RamCopy.copyRationalArray
            "fe.common.xi" "recipient.zeta")
            (.seq (.assign "recipient.n" (.var "fe.a"))
              (.seq (.assign "recipient.m" (.var "fe.a"))
                (.assign "recipient.count" (.var "fe.a2"))))))))

def prepareScoreSourceCost (A : ℕ) : ℕ :=
  2 + (71 * (A * A) + 24) + 2 + (71 * A + 24) + (71 * A + 24) + 6

/-- Input adaptation contains only calls to the imported canonical
rational-array copy program. -/
theorem prepareScoreSourceRAM_spec {A H : ℕ}
    (w : Fin A → Fin A → ℚ) (α ξ : Fin A → ℚ)
    (B : ℕ) (hB : 1 < B) (hDim : A * A + A + 1 < B)
    (hHB : H < B)
    (hw : ∀ i g, Height (w i g) H)
    (hα : ∀ i, Height (α i) H) (hξ : ∀ i, Height (ξ i) H) :
    Spec B
      (fun σ => Represents "fe.recovery.w" (RationalMatrixRows.flat w) σ ∧
        Represents "fe.common.alpha" (List.ofFn α) σ ∧
        Represents "fe.common.xi" (List.ofFn ξ) σ ∧
        (σ.arrs "recipient.values.s").length = A * A ∧
        (σ.arrs "recipient.values.n").length = A * A ∧
        (σ.arrs "recipient.values.d").length = A * A ∧
        (σ.arrs "recipient.beta.s").length = A ∧
        (σ.arrs "recipient.beta.n").length = A ∧
        (σ.arrs "recipient.beta.d").length = A ∧
        (σ.arrs "recipient.zeta.s").length = A ∧
        (σ.arrs "recipient.zeta.n").length = A ∧
        (σ.arrs "recipient.zeta.d").length = A ∧
        σ.vars "fe.a" = A ∧ σ.vars "fe.a2" = A * A)
      prepareScoreSourceRAM
      (fun _ τ => SourceData w α ξ τ ∧
        τ.vars "fe.a" = A ∧ τ.vars "fe.a2" = A * A)
      (prepareScoreSourceCost A) := by
  have hWidth : A < B := by omega
  have hWidthSquare : A * A < B := by omega
  intro σ ⟨hWσ, hAlphaσ, hXiσ, hWS, hWN, hWD, hAlphaS, hAlphaN, hAlphaD,
    hXiS, hXiN, hXiD, hAσ, hA2σ⟩
  let υ := σ.setVar "vec.n" (A * A)
  have hSetSquare : Run B (.assign "vec.n" (.var "fe.a2")) σ υ 2 := by
    simpa [υ, hA2σ] using Run.assign (evalB_var (B := B) (σ := σ) (x := "fe.a2")
      (hA2σ ▸ hWidthSquare))
  obtain ⟨θ, hCopyValues, hValuesθ, _, _⟩ :=
    (Lax109476Proofs.RamCopy.copyRationalArray_spec B (A * A) H "fe.recovery.w" "recipient.values"
      (fun t : Fin (A * A) => w (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
      hB hWidthSquare hHB (fun t => hw _ _)
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]))
      υ ⟨hWσ, hWS, hWN, hWD, by simp [υ]⟩
  have hPrefix := hSetSquare.seq hCopyValues
  have hAθ : θ.vars "fe.a" = A := (hPrefix.frame_var "fe.a" (by decide)).trans hAσ
  let ρ := θ.setVar "vec.n" A
  have hSetWidth : Run B (.assign "vec.n" (.var "fe.a")) θ ρ 2 := by
    simpa [ρ, hAθ] using Run.assign (evalB_var (B := B) (σ := θ) (x := "fe.a")
      (hAθ ▸ hWidth))
  have hBeforeBeta := hPrefix.seq hSetWidth
  have hAlphaρ : Represents "fe.common.alpha" (List.ofFn α) ρ := by
    simpa only [Represents, String.reduceAppend,
      hBeforeBeta.frame_arr "fe.common.alpha.s" (by decide),
      hBeforeBeta.frame_arr "fe.common.alpha.n" (by decide),
      hBeforeBeta.frame_arr "fe.common.alpha.d" (by decide)] using hAlphaσ
  obtain ⟨ξ₁, hCopyBeta, hBetaξ₁, _, hWidthξ₁⟩ :=
    (Lax109476Proofs.RamCopy.copyRationalArray_spec B A H "fe.common.alpha" "recipient.beta" α
      hB hWidth hHB hα
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]))
      ρ ⟨hAlphaρ,
        (run_array_length hBeforeBeta "recipient.beta.s").trans hAlphaS,
        (run_array_length hBeforeBeta "recipient.beta.n").trans hAlphaN,
        (run_array_length hBeforeBeta "recipient.beta.d").trans hAlphaD, by simp [ρ]⟩
  have hBeforeZeta := hBeforeBeta.seq hCopyBeta
  have hXiξ₁ : Represents "fe.common.xi" (List.ofFn ξ) ξ₁ := by
    simpa only [Represents, String.reduceAppend,
      hBeforeZeta.frame_arr "fe.common.xi.s" (by decide),
      hBeforeZeta.frame_arr "fe.common.xi.n" (by decide),
      hBeforeZeta.frame_arr "fe.common.xi.d" (by decide)] using hXiσ
  obtain ⟨η, hCopyZeta, hZetaη, _, _⟩ :=
    (Lax109476Proofs.RamCopy.copyRationalArray_spec B A H "fe.common.xi" "recipient.zeta" ξ
      hB hWidth hHB hξ
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]))
      ξ₁ ⟨hXiξ₁,
        (run_array_length hBeforeZeta "recipient.zeta.s").trans hXiS,
        (run_array_length hBeforeZeta "recipient.zeta.n").trans hXiN,
        (run_array_length hBeforeZeta "recipient.zeta.d").trans hXiD, hWidthξ₁⟩
  have hBeforeSize := hBeforeZeta.seq hCopyZeta
  have hAη : η.vars "fe.a" = A := (hBeforeSize.frame_var "fe.a" (by decide)).trans hAσ
  have hA2η : η.vars "fe.a2" = A * A := (hBeforeSize.frame_var "fe.a2" (by decide)).trans hA2σ
  let η₁ := η.setVar "recipient.n" A
  let η₂ := η₁.setVar "recipient.m" A
  let τ := η₂.setVar "recipient.count" (A * A)
  have hSetRows : Run B (.assign "recipient.n" (.var "fe.a")) η η₁ 2 := by
    simpa [η₁, hAη] using Run.assign (evalB_var (B := B) (σ := η) (x := "fe.a")
      (hAη ▸ hWidth))
  have hAη₁ : η₁.vars "fe.a" = A := by simpa [η₁] using hAη
  have hSetColumns : Run B (.assign "recipient.m" (.var "fe.a")) η₁ η₂ 2 := by
    simpa [η₂, hAη₁] using Run.assign (evalB_var (B := B) (σ := η₁) (x := "fe.a")
      (hAη₁ ▸ hWidth))
  have hA2η₂ : η₂.vars "fe.a2" = A * A := by simpa [η₂, η₁] using hA2η
  have hSetCount : Run B (.assign "recipient.count" (.var "fe.a2")) η₂ τ 2 := by
    simpa [τ, hA2η₂] using Run.assign (evalB_var (B := B) (σ := η₂) (x := "fe.a2")
      (hA2η₂ ▸ hWidthSquare))
  have hRest := hSetRows.seq (hSetColumns.seq hSetCount)
  have hValuesτ : Represents "recipient.values" (Lax109476Proofs.RamMatrixStorage.flatten w) τ := by
    rw [← flat_eq_flatten]
    have hValuesRun := hSetWidth.seq (hCopyBeta.seq (hCopyZeta.seq hRest))
    simpa only [Represents, RationalMatrixRows.flat, String.reduceAppend,
      hValuesRun.frame_arr "recipient.values.s" (by decide),
      hValuesRun.frame_arr "recipient.values.n" (by decide),
      hValuesRun.frame_arr "recipient.values.d" (by decide)] using hValuesθ
  have hBetaτ : Represents "recipient.beta" (List.ofFn α) τ := by
    have hBetaRun := hCopyZeta.seq hRest
    simpa only [Represents, String.reduceAppend,
      hBetaRun.frame_arr "recipient.beta.s" (by decide),
      hBetaRun.frame_arr "recipient.beta.n" (by decide),
      hBetaRun.frame_arr "recipient.beta.d" (by decide)] using hBetaξ₁
  have hZetaτ : Represents "recipient.zeta" (List.ofFn ξ) τ := by
    simpa [τ, η₂, η₁, Represents] using hZetaη
  refine ⟨τ, ?_, ⟨hValuesτ, hBetaτ, hZetaτ, by simp [τ, η₂, η₁],
    by simp [τ, η₂, η₁], by simp [τ]⟩,
    by simpa [τ, η₂, η₁] using hAη, by simpa [τ, η₂, η₁] using hA2η⟩
  convert hSetSquare.seq (hCopyValues.seq (hSetWidth.seq (hCopyBeta.seq (hCopyZeta.seq hRest))))
    using 1 <;> simp only [prepareScoreSourceRAM, prepareScoreSourceCost] <;> omega

/-- Compute the price vector without a supplied score bank. -/
def program : Com :=
  .seq prepareScoreSourceRAM
    (.seq (.assign "vec.n" (.var "fe.a2"))
      (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray "recipient.scores")
        (.seq ComparisonRecipientScoreBankRAM.fillBank MinimalPriceVectorRAM.program)))

def programCost (A H : ℕ) : ℕ :=
  prepareScoreSourceCost A + 2 + (33 * (A * A) + 18) +
    ((80 + ComparisonRecipientScoreEntryRAM.scoreArithmeticCost H) * (A * A) + 6) +
    MinimalPriceVectorRAM.programCost A

/-- The exact valuation, welfare-weight, and row-potential inputs yield
all of the manuscript's minimal supporting prices by one fixed program. -/
theorem program_spec {A H : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℚ) (α ξ : Fin A → ℚ)
    (B : ℕ) (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hα : ∀ i, Height (α i) H) (hξ : ∀ i, Height (ξ i) H)
    (hWidth : WordBounds A H B) :
    Spec B
      (fun σ => Represents "fe.recovery.w" (RationalMatrixRows.flat w) σ ∧
        Represents "fe.common.alpha" (List.ofFn α) σ ∧
        Represents "fe.common.xi" (List.ofFn ξ) σ ∧
        (σ.arrs "recipient.values.s").length = A * A ∧
        (σ.arrs "recipient.values.n").length = A * A ∧
        (σ.arrs "recipient.values.d").length = A * A ∧
        (σ.arrs "recipient.beta.s").length = A ∧
        (σ.arrs "recipient.beta.n").length = A ∧
        (σ.arrs "recipient.beta.d").length = A ∧
        (σ.arrs "recipient.zeta.s").length = A ∧
        (σ.arrs "recipient.zeta.n").length = A ∧
        (σ.arrs "recipient.zeta.d").length = A ∧
        (σ.arrs "recipient.scores.s").length = A * A ∧
        (σ.arrs "recipient.scores.n").length = A * A ∧
        (σ.arrs "recipient.scores.d").length = A * A ∧
        (σ.arrs "fe.common.price.s").length = A ∧
        (σ.arrs "fe.common.price.n").length = A ∧
        (σ.arrs "fe.common.price.d").length = A ∧
        σ.vars "fe.a" = A ∧ σ.vars "fe.a2" = A * A)
      program
      (fun _ τ => Represents "fe.common.price"
          (List.ofFn (RationalCommonLP.minimalPriceRat hA w α ξ)) τ ∧
        τ.vars "fe.a" = A ∧ τ.vars "fe.a2" = A * A)
      (programCost A H) := by
  have hB : 1 < B := by have := hWidth.multiply; nlinarith
  have hHB : H < B := by have := hWidth.multiply; nlinarith
  have hScoreB : 2 * H ^ 3 < B := by have := hWidth.maximum; nlinarith
  have hWidthSquare : A * A < B := by have := hWidth.dimensions; omega
  have hWidthA : A < B := by have := hWidth.dimensions; omega
  intro σ ⟨hW, hAlpha, hXi, hWS, hWN, hWD, hAlphaS, hAlphaN, hAlphaD, hXiS, hXiN, hXiD,
    hScoreS, hScoreN, hScoreD, hPriceS, hPriceN, hPriceD, hAσ, hA2σ⟩
  obtain ⟨υ, hPrepare, hDataυ, hAυ, hA2υ⟩ :=
    prepareScoreSourceRAM_spec w α ξ B hB hWidth.dimensions hHB hw hα hξ
      σ ⟨hW, hAlpha, hXi, hWS, hWN, hWD, hAlphaS, hAlphaN, hAlphaD, hXiS, hXiN, hXiD, hAσ, hA2σ⟩
  let θ := υ.setVar "vec.n" (A * A)
  have hSetSquare : Run B (.assign "vec.n" (.var "fe.a2")) υ θ 2 := by
    simpa [θ, hA2υ] using Run.assign (evalB_var (B := B) (σ := υ) (x := "fe.a2")
      (hA2υ ▸ hWidthSquare))
  have hBeforeClear := hPrepare.seq hSetSquare
  obtain ⟨ρ, hClear, hCleared, _, _⟩ :=
    (Lax109476Proofs.RamZeroArray.zeroRationalArray_spec B (A * A) "recipient.scores" hWidthSquare hB)
      θ ⟨(run_array_length hBeforeClear "recipient.scores.s").trans hScoreS,
        (run_array_length hBeforeClear "recipient.scores.n").trans hScoreN,
        (run_array_length hBeforeClear "recipient.scores.d").trans hScoreD, by simp [θ]⟩
  have hSourceFrame := hSetSquare.seq hClear
  have hDataρ : SourceData w α ξ ρ := by
    simpa only [SourceData, Represents, String.reduceAppend,
      hSourceFrame.frame_arr "recipient.values.s" (by decide),
      hSourceFrame.frame_arr "recipient.values.n" (by decide),
      hSourceFrame.frame_arr "recipient.values.d" (by decide),
      hSourceFrame.frame_arr "recipient.beta.s" (by decide),
      hSourceFrame.frame_arr "recipient.beta.n" (by decide),
      hSourceFrame.frame_arr "recipient.beta.d" (by decide),
      hSourceFrame.frame_arr "recipient.zeta.s" (by decide),
      hSourceFrame.frame_arr "recipient.zeta.n" (by decide),
      hSourceFrame.frame_arr "recipient.zeta.d" (by decide),
      hSourceFrame.frame_var "recipient.n" (by decide),
      hSourceFrame.frame_var "recipient.m" (by decide),
      hSourceFrame.frame_var "recipient.count" (by decide)] using hDataυ
  obtain ⟨η, hFillScores, _, hScores⟩ :=
    (ComparisonRecipientScoreBankRAM.fillBank_spec hA w α ξ B H hH hHB
      hWidthA hWidthA hWidthSquare hWidth.product hWidth.multiply hWidth.subtract hScoreB hw hα hξ)
      ρ ⟨hDataρ, hCleared⟩
  have hBeforePrices := hBeforeClear.seq (hClear.seq hFillScores)
  obtain ⟨τ, hPrices, hPrice, _, hAτ⟩ :=
    (MinimalPriceVectorRAM.program_spec hA w α ξ B hH hw hα hξ
      hWidth.dimensions hWidth.maximum) η
      ⟨hScores, (run_array_length hBeforePrices "fe.common.price.s").trans hPriceS,
        (run_array_length hBeforePrices "fe.common.price.n").trans hPriceN,
        (run_array_length hBeforePrices "fe.common.price.d").trans hPriceD,
        (hBeforePrices.frame_var "fe.a" (by decide)).trans hAσ⟩
  have hRun : Run B program σ τ (programCost A H) := by
    simpa [program, programCost, Nat.add_assoc] using
      hPrepare.seq (hSetSquare.seq (hClear.seq (hFillScores.seq hPrices)))
  exact ⟨τ, hRun, hPrice, hAτ, (hRun.frame_var "fe.a2" (by decide)).trans hA2σ⟩

end MinimalPriceFromDualRAM
end FairDivision.FE.Hardness
