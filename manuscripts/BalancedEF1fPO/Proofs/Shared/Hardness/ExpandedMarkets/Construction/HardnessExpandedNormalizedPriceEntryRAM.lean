import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalNormalizedPrices
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryScalarArrayRAM
import ArithmeticPrograms.Rational.RamStoredRationalInverse
import Lax109476Proofs.RamFractionInterface
import Lax109476Proofs.RamRationalScalars
import Lax109476Proofs.RamFrame
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Normalize and cut off one physical copied-good price

The actual largest expenditure has already been inverted by the
shared named-scalar inversion routine. This fixed command reads one
minimal price, multiplies by that inverse, and applies the manuscript's
weak cutoff test. Equality with the cutoff takes the zero branch.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace NormalizedPriceEntryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds

private def zero : Com :=
  .seq (.assign "rat.s" (.lit 0))
    (.seq (.assign "rat.n" (.lit 0)) (.assign "rat.d" (.lit 1)))

private def recoverNormalizedPrice : Com :=
  RecoveryScalarArrayRAM.scalarToResult "fe.common.normalprice"

/-- Exact normalization followed by the paper's `price ≤ rho` test. -/
def program : Com :=
  .seq (loadLeft "fe.common.price")
    (.seq (readRight "fe.common.inverse")
      (.seq Lax109476Proofs.RamRational.multiplyFraction
        (.seq (save "fe.common.normalprice")
          (.seq (readLeft "fe.common.normalprice")
            (.seq (readRight "fe.common.rho")
              (.seq Lax109476Proofs.RamComparison.compareFraction
                (.ite (.eq (.var "cmp.le") (.lit 1)) zero recoverNormalizedPrice)))))))

def programCost (H : ℕ) : ℕ := 72 * H.size + 170

/-- The rational product and cutoff have an explicit common height. -/
theorem cutoff_height {A H : ℕ}
    (p : Fin A → ℚ) (b ρ : ℚ) (g : Fin A)
    (hH : 1 ≤ H) (hp : Height (p g) H) (hb : Height b H) :
    Height (priceAfterCutoffRat (normalizedPriceRat p b) ρ g) (H * H) := by
  have hProduct := height_div (p g) b H H hp hb
  by_cases h : p g / b ≤ ρ
  · simpa [priceAfterCutoffRat, normalizedPriceRat, h] using
      height_mono (0 : ℚ) height_zero (by nlinarith : 1 ≤ H * H)
  · simpa [priceAfterCutoffRat, normalizedPriceRat, h] using hProduct

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1800000 in
/-- Physical one-cell theorem with no normalized price supplied in the
input state. The inverse is the actual computed reciprocal of `b`. -/
theorem program_spec {A H : ℕ}
    (p : Fin A → ℚ) (b ρ : ℚ) (g : Fin A)
    (B : ℕ) (hH : 1 ≤ H) (hAB : A < B)
    (hp : ∀ j, Height (p j) H) (hb : Height b H) (hρ : Height ρ H)
    (hMultiply : 2 * H ^ 2 + 3 < B)
    (hCompare : 2 * (H * H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Represents "fe.common.price" (List.ofFn p) σ ∧
        Value "fe.common.inverse" b⁻¹ σ ∧
        Value "fe.common.rho" ρ σ ∧ σ.vars "vec.i" = g.val)
      program
      (fun σ τ => Lax109476Proofs.RamRational.FractionOutput
          (priceAfterCutoffRat (normalizedPriceRat p b) ρ g) τ ∧
        τ.arrs = σ.arrs ∧
        Value "fe.common.inverse" b⁻¹ τ ∧
        Value "fe.common.rho" ρ τ)
      (programCost H) := by
  have hB : 1 < B := by nlinarith
  have hHB : H < B := by nlinarith
  have hProductB : H * H < B := by nlinarith
  have hHH : H ≤ H * H := by nlinarith
  have hInverse := height_inv b H hb
  have hProduct := height_mul (p g) b⁻¹ H H (hp g) hInverse
  have hCutoff := cutoff_height p b ρ g hH (hp g) hb
  let fields := ["fe.common.inverse.s", "fe.common.inverse.n", "fe.common.inverse.d",
    "fe.common.rho.s", "fe.common.rho.n", "fe.common.rho.d"]
  let normalFields := fields ++
    ["fe.common.normalprice.s", "fe.common.normalprice.n", "fe.common.normalprice.d"]
  have hLoadBase := loadLeft_spec B "fe.common.price" (List.ofFn p) g.val
    (by simp) hB (g.isLt.trans hAB)
    (by simpa using (hp g).1.trans_lt hHB)
    (by simpa using (hp g).2.trans_lt hHB)
  have hLoad := spec_with_fields fields
    (hLoadBase.post (fun _ τ _ h => leftValue_of_output _ τ (by simpa using h)))
    (by
      intro a ha
      simp [fields] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by decide)
  have hInverseRead := spec_with_fields (fields ++ ["left.s", "left.n", "left.d"])
    (readRight_spec B "fe.common.inverse" b⁻¹ hB
      (hInverse.1.trans_lt hHB) (hInverse.2.trans_lt hHB) (by
        simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]))
    (by
      intro a ha
      simp [fields] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by decide)
  have hMul := spec_with_fields fields
    (multiply_spec B H (p g) b⁻¹ hMultiply (hp g) hInverse)
    (by
      intro a ha
      simp [fields] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by decide)
  have hSave := spec_with_fields fields
    (save_spec B "fe.common.normalprice" (p g * b⁻¹) hB
      (hProduct.1.trans_lt hProductB) (hProduct.2.trans_lt hProductB) (by
        simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]))
    (by
      intro a ha
      simp [fields] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by decide)
  have hNormal := spec_with_fields normalFields
    (readLeft_spec B "fe.common.normalprice" (p g * b⁻¹) hB
      (hProduct.1.trans_lt hProductB) (hProduct.2.trans_lt hProductB) (by
        simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]))
    (by
      intro a ha
      simp [normalFields, fields] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)
  have hRho := spec_with_fields (normalFields ++ ["left.s", "left.n", "left.d"])
    (readRight_spec B "fe.common.rho" ρ hB
      (hρ.1.trans_lt hHB) (hρ.2.trans_lt hHB) (by
        simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]))
    (by
      intro a ha
      simp [normalFields, fields] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)
  have hComparison := spec_with_fields normalFields
    (compare_spec B (H * H) (p g * b⁻¹) ρ hCompare hProduct
      (height_mono _ hρ hHH))
    (by
      intro a ha
      simp [normalFields, fields] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)
  have hResult := spec_with_fields normalFields
    (RecoveryScalarArrayRAM.scalarToResult_spec "fe.common.normalprice"
      (p g * b⁻¹) B (H * H) hB hProductB hProduct (by
        simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]))
    (by
      intro a ha
      simp [normalFields, fields] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)
  have keepValue {F : List String} {σ τ : Env} (hF : FieldsAgree F σ τ)
      (name : String) (q : ℚ)
      (hs : name ++ ".s" ∈ F) (hn : name ++ ".n" ∈ F) (hd : name ++ ".d" ∈ F)
      (h : Value name q σ) : Value name q τ := by
    unfold Value
    rw [hF _ hs, hF _ hn, hF _ hd]
    exact h
  have keepLeft {F : List String} {σ τ : Env} (hF : FieldsAgree F σ τ)
      (hs : "left.s" ∈ F) (hn : "left.n" ∈ F) (hd : "left.d" ∈ F)
      (q : ℚ) (h : LeftValue q σ) : LeftValue q τ := by
    unfold LeftValue
    rw [hF _ hs, hF _ hn, hF _ hd]
    exact h
  have keepRho {F : List String} {σ τ : Env} (hF : FieldsAgree F σ τ)
      (hSubset : ∀ field ∈ fields, field ∈ F)
      (h : Value "fe.common.rho" ρ σ) : Value "fe.common.rho" ρ τ :=
    keepValue hF _ _ (hSubset _ (by decide)) (hSubset _ (by decide)) (hSubset _ (by decide)) h
  have keepNormal {F : List String} {σ τ : Env} (hF : FieldsAgree F σ τ)
      (hSubset : ∀ field ∈ normalFields, field ∈ F)
      (h : Value "fe.common.normalprice" (p g * b⁻¹) σ) :
      Value "fe.common.normalprice" (p g * b⁻¹) τ :=
    keepValue hF _ _ (hSubset _ (by decide)) (hSubset _ (by decide)) (hSubset _ (by decide)) h
  intro σ ⟨hPriceσ, hInvσ, hRhoσ, hCursorσ⟩
  obtain ⟨σ₁, hrLoad, hl₁, hf₁, _⟩ := hLoad σ ⟨hPriceσ, hCursorσ⟩
  have hInv₁ : Value "fe.common.inverse" b⁻¹ σ₁ :=
    keepValue hf₁ _ _ (by decide) (by decide) (by decide) hInvσ
  have hRho₁ := keepRho hf₁ (fun _ h => h) hRhoσ
  obtain ⟨σ₂, hrInv, hr₂, hf₂, _⟩ := hInverseRead σ₁ hInv₁
  have hl₂ := keepLeft hf₂ (by decide) (by decide) (by decide) _ hl₁
  have hRho₂ := keepRho hf₂ (fun a ha => List.mem_append_left _ ha) hRho₁
  obtain ⟨σ₃, hrMul, hp₃, hf₃, _⟩ := hMul σ₂ ⟨hl₂, hr₂⟩
  have hRho₃ := keepRho hf₃ (fun _ h => h) hRho₂
  obtain ⟨σ₄, hrSave, hn₄, hf₄, _⟩ := hSave σ₃ hp₃
  have hRho₄ := keepRho hf₄ (fun _ h => h) hRho₃
  obtain ⟨σ₅, hrNormal, hl₅, hf₅, _⟩ := hNormal σ₄ hn₄
  have hRho₅ := keepRho hf₅ (fun a ha => List.mem_append_left _ ha) hRho₄
  have hn₅ := keepNormal hf₅ (fun _ h => h) hn₄
  obtain ⟨σ₆, hrRho, hr₆, hf₆, _⟩ := hRho σ₅ hRho₅
  have hl₆ := keepLeft hf₆ (by decide) (by decide) (by decide) _ hl₅
  have hn₆ := keepNormal hf₆ (fun a ha => List.mem_append_left _ ha) hn₅
  obtain ⟨σ₇, hrCompare, ⟨hFlag, hOrder⟩, hf₇, _⟩ := hComparison σ₆ ⟨hl₆, hr₆⟩
  have hn₇ := keepNormal hf₇ (fun _ h => h) hn₆
  have hEval := evalB_condEq (evalB_var (B := B) (σ := σ₇) (x := "cmp.le")
    (hFlag.trans_lt hB)) (evalB_lit hB)
  have hZero : Spec B (fun _ => True) zero
      (fun _ τ => Lax109476Proofs.RamRational.FractionOutput 0 τ) 6 := by
    intro s _
    run_vcg
    all_goals simp [zero, Lax109476Proofs.RamRational.FractionOutput,
      Lax109476Proofs.RamRational.fractionValue]
  have hTail : ∃ τ, Run B (.ite (.eq (.var "cmp.le") (.lit 1))
      zero recoverNormalizedPrice) σ₇ τ 10 ∧
      Lax109476Proofs.RamRational.FractionOutput
        (priceAfterCutoffRat (normalizedPriceRat p b) ρ g) τ := by
    have hQuot : p g / b = p g * b⁻¹ := div_eq_mul_inv _ _
    by_cases hCut : p g * b⁻¹ ≤ ρ
    · have hEq := hOrder.mpr hCut
      obtain ⟨τ, hrZero, hOut⟩ := hZero σ₇ trivial
      exact ⟨τ, by
        have hEval' : (Cond.eq (.var "cmp.le") (.lit 1)).evalB B σ₇ = some true := by
          have hb : ((1 : ℕ) == 1) = true := by decide
          rwa [hEq, hb] at hEval
        exact (Run.ite_true hEval' hrZero).mono (by decide), by
          simpa only [priceAfterCutoffRat, normalizedPriceRat, hQuot, hCut, ite_true] using hOut⟩
    · have hNe := mt hOrder.mp hCut
      obtain ⟨τ, hrResult, hOut, _⟩ := hResult σ₇ hn₇
      exact ⟨τ, by
        have hEval' : (Cond.eq (.var "cmp.le") (.lit 1)).evalB B σ₇ = some false := by
          have hZeroFlag : σ₇.vars "cmp.le" = 0 := by omega
          have hb : ((0 : ℕ) == 1) = false := by decide
          rwa [hZeroFlag, hb] at hEval
        exact (Run.ite_false hEval' hrResult).mono (by decide), by
          simpa only [recoverNormalizedPrice, priceAfterCutoffRat, normalizedPriceRat, hQuot, hCut, ite_false] using hOut⟩
  obtain ⟨τ, hrTail, hOut⟩ := hTail
  have hRun : Run B program σ τ (programCost H) := by
    unfold program
    exact (hrLoad.seq (hrInv.seq (hrMul.seq (hrSave.seq
      (hrNormal.seq (hrRho.seq (hrCompare.seq hrTail))))))).mono (by unfold programCost; omega)
  have hFrame : FieldsAgree fields σ τ := by
    intro name hn
    apply hRun.frame_var
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨τ, hRun, hOut, hRun.frame_arrs_eqOn (by decide),
    keepValue hFrame _ _ (by decide) (by decide) (by decide) hInvσ,
    keepRho hFrame (fun _ h => h) hRhoσ⟩

end NormalizedPriceEntryRAM
end FairDivision.FE.Hardness
