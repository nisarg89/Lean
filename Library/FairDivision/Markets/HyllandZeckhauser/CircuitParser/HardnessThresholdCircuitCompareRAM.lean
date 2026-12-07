import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitCoordinateSelectRAM
import Lax109476Proofs.RamFractionInterface
import Lax109476Proofs.RamScalarFrame

/-!
# Exact rational comparisons for one Pure-Circuit answer value

The source decoder tests `q ≤ κ`, then (if needed) `1-κ ≤ q`.
These two fixed RAM programs use the pinned rational cross-product
comparator. They expose the Boolean comparison flags needed by the
value-code writer. A subsequent module must save the first flag, run
the second comparison conditionally, and loop over original wires.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitCompareRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds

/-- Compare the selected coordinate `q` to the lower threshold `κ`. -/
def compareLowerThreshold : Com :=
  .seq resultToLeft
    (.seq (readRight "threshold.kappa")
      Lax109476Proofs.RamComparison.compareFraction)

/-- The comparator's physical flag is exactly the first branch test in
`thresholdDecodeRational`. -/
theorem compareLowerThreshold_spec
    (B M : ℕ) (q κ : ℚ)
    (hB : 2 * M ^ 2 + 3 < B)
    (hq : Height q M) (hκ : Height κ M) :
    Spec B
      (fun σ => FractionOutput q σ ∧
        Value "threshold.kappa" κ σ)
      compareLowerThreshold
      (fun _ τ =>
        τ.vars "cmp.le" ≤ 1 ∧
        (τ.vars "cmp.le" = 1 ↔ q ≤ κ))
      52 := by
  have h1 : 1 < B := by nlinarith
  have hMB : M < B := by nlinarith
  intro σ ⟨hqσ, hκσ⟩
  obtain ⟨υ, hcopy, hleft⟩ :=
    resultToLeft_spec B q h1
      (hq.1.trans_lt hMB) (hq.2.trans_lt hMB)
      σ hqσ
  have hκυ : Value "threshold.kappa" κ υ :=
    Lax109476Proofs.RamScalarFrame.value_frame
      hcopy "threshold.kappa" κ hκσ
      (by decide) (by decide) (by decide)
  obtain ⟨θ, hrightRun, hright⟩ :=
    readRight_spec B "threshold.kappa" κ h1
      (hκ.1.trans_lt hMB) (hκ.2.trans_lt hMB)
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]) υ hκυ
  have hleftυ : Value "left" q υ := by
    simpa [Value, LeftValue] using hleft
  have hleftθ : LeftValue q θ := by
    have h := Lax109476Proofs.RamScalarFrame.value_frame
      hrightRun "left" q hleftυ
      (by decide) (by decide) (by decide)
    simpa [Value, LeftValue] using h
  obtain ⟨τ, hcompare, hflag⟩ :=
    compare_spec B M q κ hB hq hκ θ
      ⟨hleftθ, hright⟩
  refine ⟨τ, ?_, hflag⟩
  simpa [compareLowerThreshold] using
    hcopy.seq (hrightRun.seq hcompare)

/-- Compare the upper threshold `1-κ` to the selected coordinate `q`.
The order is reversed so the same `cmp.le` flag means `1-κ ≤ q`. -/
def compareUpperThreshold : Com :=
  .seq resultToRight
    (.seq (readLeft "threshold.upper")
      Lax109476Proofs.RamComparison.compareFraction)

theorem compareUpperThreshold_spec
    (B M : ℕ) (q upper : ℚ)
    (hB : 2 * M ^ 2 + 3 < B)
    (hq : Height q M) (hupper : Height upper M) :
    Spec B
      (fun σ => FractionOutput q σ ∧
        Value "threshold.upper" upper σ)
      compareUpperThreshold
      (fun _ τ =>
        τ.vars "cmp.le" ≤ 1 ∧
        (τ.vars "cmp.le" = 1 ↔ upper ≤ q))
      52 := by
  have h1 : 1 < B := by nlinarith
  have hMB : M < B := by nlinarith
  intro σ ⟨hqσ, hupperσ⟩
  obtain ⟨υ, hcopy, hright⟩ :=
    resultToRight_spec B q h1
      (hq.1.trans_lt hMB) (hq.2.trans_lt hMB)
      σ hqσ
  have hupperυ : Value "threshold.upper" upper υ :=
    Lax109476Proofs.RamScalarFrame.value_frame
      hcopy "threshold.upper" upper hupperσ
      (by decide) (by decide) (by decide)
  obtain ⟨θ, hleftRun, hleft⟩ :=
    readLeft_spec B "threshold.upper" upper h1
      (hupper.1.trans_lt hMB)
      (hupper.2.trans_lt hMB)
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]) υ hupperυ
  have hrightυ : Value "right" q υ := by
    simpa [Value, RightValue] using hright
  have hrightθ : RightValue q θ := by
    have h := Lax109476Proofs.RamScalarFrame.value_frame
      hleftRun "right" q hrightυ
      (by decide) (by decide) (by decide)
    simpa [Value, RightValue] using h
  obtain ⟨τ, hcompare, hflag⟩ :=
    compare_spec B M upper q hB hupper hq θ
      ⟨hleft, hrightθ⟩
  refine ⟨τ, ?_, hflag⟩
  simpa [compareUpperThreshold] using
    hcopy.seq (hleftRun.seq hcompare)


/-- The lower comparison flag must be saved before the upper comparison
reuses `cmp.le`. -/
def compareBothThresholds : Com :=
  .seq compareLowerThreshold
    (.seq (.assign "circuit.low" (.var "cmp.le"))
      compareUpperThreshold)

/-- Two exact comparisons on the same selected coordinate. The second
comparison does not change the saved result of the first. -/
theorem compareBothThresholds_spec
    (B M : ℕ) (q κ : ℚ)
    (hB : 2 * M ^ 2 + 3 < B)
    (hq : Height q M) (hκ : Height κ M)
    (hupper : Height ((1 : ℚ) - κ) M) :
    Spec B
      (fun σ =>
        FractionOutput q σ ∧
        Value "threshold.kappa" κ σ ∧
        Value "threshold.upper" (1 - κ) σ)
      compareBothThresholds
      (fun _ τ =>
        (τ.vars "circuit.low" = 1 ↔ q ≤ κ) ∧
        (τ.vars "cmp.le" = 1 ↔ (1 : ℚ) - κ ≤ q) ∧
        τ.vars "circuit.low" ≤ 1 ∧
        τ.vars "cmp.le" ≤ 1)
      106 := by
  have h1 : 1 < B := by nlinarith
  intro σ ⟨hqσ, hκσ, hupperσ⟩
  obtain ⟨υ, hlowRun, hlowBound, hlowFlag⟩ :=
    compareLowerThreshold_spec B M q κ hB hq hκ
      σ ⟨hqσ, hκσ⟩
  have hqυ : FractionOutput q υ :=
    Lax109476Proofs.RamScalarFrame.fraction_frame
      hlowRun q hqσ (by decide) (by decide) (by decide)
  have hupperυ : Value "threshold.upper" (1 - κ) υ :=
    Lax109476Proofs.RamScalarFrame.value_frame
      hlowRun "threshold.upper" (1 - κ) hupperσ
      (by decide) (by decide) (by decide)
  have hlowB : υ.vars "cmp.le" < B :=
    hlowBound.trans_lt h1
  have heval : (Expr.var "cmp.le").evalB B υ =
      some (υ.vars "cmp.le") := evalB_var hlowB
  let θ := υ.setVar "circuit.low" (υ.vars "cmp.le")
  have hsave : Run B
      (.assign "circuit.low" (.var "cmp.le")) υ θ 2 := by
    simpa [θ, Expr.size] using Run.assign heval
  have hqθ : FractionOutput q θ :=
    Lax109476Proofs.RamScalarFrame.fraction_frame
      hsave q hqυ (by decide) (by decide) (by decide)
  have hupperθ : Value "threshold.upper" (1 - κ) θ :=
    Lax109476Proofs.RamScalarFrame.value_frame
      hsave "threshold.upper" (1 - κ) hupperυ
      (by decide) (by decide) (by decide)
  obtain ⟨τ, hhighRun, hhighBound, hhighFlag⟩ :=
    compareUpperThreshold_spec B M q (1 - κ)
      hB hq hupper θ ⟨hqθ, hupperθ⟩
  have hsaveτ : τ.vars "circuit.low" = υ.vars "cmp.le" := by
    rw [hhighRun.frame_var "circuit.low" (by decide)]
    simp [θ]
  refine ⟨τ, ?_, ?_, hhighFlag, ?_, hhighBound⟩
  · simpa [compareBothThresholds] using
      hlowRun.seq (hsave.seq hhighRun)
  · rw [hsaveτ]
    exact hlowFlag
  · rw [hsaveτ]
    exact hlowBound

/-- The two physical flag meanings select exactly the manuscript's
three-valued rational threshold classification. -/
theorem value_of_comparison_flags
    (q κ : ℚ) (low high : ℕ)
    (hlow : low = 1 ↔ q ≤ κ)
    (hhigh : high = 1 ↔ (1 : ℚ) - κ ≤ q) :
    (if low = 1 then PureValue.zero
      else if high = 1 then PureValue.one
      else PureValue.garbage) =
      thresholdDecodeRational κ q := by
  simp only [thresholdDecodeRational, ← hlow, ← hhigh]

end CircuitCompareRAM
end FairDivision.FE.Hardness
