import Algorithms.Complexity.StrongSperner.Geometry.HardnessStrongSpernerBoundaryCoordinateSetupRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedBoundaryRowRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerLabelBoolGateLoadRAM
import Mathlib.Tactic

/-!
# Full corrected unary label gate bank after boundary gates

For each coordinate, a fixed address setup precedes the four-gate
boundary row. At the end the three `label.*` columns are exactly the
corrected unary label circuit used by the manuscript.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedBoundaryTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBoundaryCoordinateSetupRAM
open StrongSpernerCorrectedBoundaryRowRAM
open StrongSpernerCorrectedBoundaryNumeric
open StrongSpernerLabelBoolGateStoreRAM
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerRawDescriptorFinish

def boundaryTableBody : Com :=
  .seq prepareBoundaryCoordinate
    (.seq emitCorrectedBoundaryRow
      (.assign "unary.boundary.coordinate"
        (.add (.var "unary.boundary.coordinate")
          (.lit 1))))

def emitCorrectedBoundaryTable : Com :=
  .seq (.assign "unary.boundary.coordinate" (.lit 0))
    (.while (.lt (.var "unary.boundary.coordinate") (.var "unary.boundary.coordinate.limit")) boundaryTableBody)

private def TableInvariant
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let P := C.unaryCorrectedLabelCircuit hM
  ρ.vars "unary.boundary.coordinate" ≤ N ∧
    ρ.vars "unary.boundary.coordinate.limit" = N ∧
    ρ.vars "unary.boundary.slot.limit" = 4 ∧
    ρ.vars "unary.decoderGateCount" =
      unaryDecoderGates M ∧
    ρ.vars "unary.exactBase" =
      unaryDecoderThresholdGates M ∧
    ρ.vars "unary.twiceM" = 2 * M ∧
    ρ.vars "unary.boundary.rawGateBase" =
      N * unaryDecoderGates M + gates ∧
    ρ.vars "unary.rawBase" =
      N * unaryDecoderGates M ∧
    ρ.vars "raw.gate.i" =
      boundaryReference N M gates
        (ρ.vars "unary.boundary.coordinate") 0 ∧
    LabelBoolGatePrefixes P
      (boundaryReference N M gates
        (ρ.vars "unary.boundary.coordinate") 0) ρ ∧
    RawSourceDescriptorArrays C ρ ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitCorrectedBoundaryTable_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (hB : 9 < B)
    (hNB : N < B)
    (hGatesB : gates < B)
    (hUnaryInputs : N * M < B)
    (hDecoderB : unaryDecoderGates M < B)
    (hExactBaseB :
      unaryDecoderThresholdGates M < B)
    (hTwiceMB : 2 * M < B)
    (hRawBaseB : N * unaryDecoderGates M < B)
    (hRawGateBaseB :
      N * unaryDecoderGates M + gates < B)
    (hCorrected :
      N * unaryDecoderGates M + gates + N * 4 < B)
    (hCoordinateBounds : ∀ coordinate : Fin N,
      unaryDecoderGates M * coordinate.val < B ∧
      unaryDecoderGates M * coordinate.val +
        unaryDecoderThresholdGates M < B ∧
      exactReference N M 0
        coordinate.val < B ∧
      exactReference N M 1
        coordinate.val < B ∧
      exactReference N M M
        coordinate.val < B ∧
      4 * coordinate.val < B ∧
      boundaryReference N M gates
        coordinate.val 0 < B ∧
      boundaryReference N M gates
        coordinate.val 1 < B ∧
      boundaryReference N M gates
        coordinate.val 2 < B ∧
      N * unaryDecoderGates M +
        (C.circuit.output coordinate).val < B) :
    let P := C.unaryCorrectedLabelCircuit hM
    Spec B
      (fun σ =>
        σ.vars "unary.boundary.coordinate.limit" = N ∧
        σ.vars "unary.boundary.slot.limit" = 4 ∧
        σ.vars "unary.decoderGateCount" =
          unaryDecoderGates M ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        σ.vars "unary.twiceM" = 2 * M ∧
        σ.vars "unary.boundary.rawGateBase" =
          N * unaryDecoderGates M + gates ∧
        σ.vars "unary.rawBase" =
          N * unaryDecoderGates M ∧
        σ.vars "raw.gate.i" =
          N * unaryDecoderGates M + gates ∧
        LabelBoolGatePrefixes P
          (N * unaryDecoderGates M + gates) σ ∧
        RawSourceDescriptorArrays C σ)
      emitCorrectedBoundaryTable
      (fun σ τ =>
        LabelBoolGateArrays P τ ∧
        RawSourceDescriptorArrays C τ ∧
        τ.vars "raw.gate.i" =
          N * unaryDecoderGates M + gates + N * 4 ∧
        τ.vars "unary.boundary.coordinate" = N ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((41 + ((47 + 4) * 4 + 6) + 4 + 4) *
        N + 6) := by
  dsimp
  intro σ ⟨hCoordLimitσ, hSlotLimitσ,
    hDecoderσ, hExactσ,
    hTwiceσ, hRawGateBaseσ,
    hRawBaseσ, hCursorσ,
    hPrefixσ, hRawσ⟩
  let P := C.unaryCorrectedLabelCircuit hM
  let I := TableInvariant C hM σ.inp σ.out
  let rowCost := (47 + 4) * 4 + 6
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "unary.boundary.coordinate" < N)
      boundaryTableBody
      (fun ρ θ => I θ ∧
        θ.vars "unary.boundary.coordinate" =
          ρ.vars "unary.boundary.coordinate" + 1)
      (41 + rowCost + 4) := by
    intro ρ ⟨⟨hCoordLe, hCoordLimitρ,
      hSlotLimitρ, hDecoderρ,
      hExactρ, hTwiceρ,
      hRawGateBaseρ, hRawBaseρ,
      hCursorρ, hPrefixρ,
      hRawρ, hinρ, houtρ⟩,
      hlt⟩
    let k := ρ.vars "unary.boundary.coordinate"
    let coordinate : Fin N := ⟨k, hlt⟩
    obtain ⟨hCoordBaseB, hExactSumB,
      he0B, he1B, heMB,
      hFourB, hb0B, hb1B,
      hb2B, hOutputB⟩ :=
      hCoordinateBounds coordinate
    obtain ⟨υ, rSetup, hPreparedυ,
      hRawυ, hinυ, houtυ⟩ :=
      (prepareBoundaryCoordinate_spec
        C hM coordinate hB hNB
        hGatesB hDecoderB
        hExactBaseB hTwiceMB
        hCoordBaseB hExactSumB
        he0B he1B heMB
        hRawBaseB hRawGateBaseB
        hFourB hb0B hb1B hb2B
        hOutputB)
        ρ ⟨hRawρ, rfl,
          hDecoderρ, hExactρ,
          hTwiceρ, hRawGateBaseρ,
          hRawBaseρ⟩
    have hSlotLimitυ :
        υ.vars "unary.boundary.slot.limit" = 4 := by
      rw [rSetup.frame_var
        "unary.boundary.slot.limit"
          (by decide)]
      exact hSlotLimitρ
    have hCursorυ : υ.vars "raw.gate.i" =
        boundaryReference N M gates k 0 := by
      rw [rSetup.frame_var "raw.gate.i"
        (by decide)]
      exact hCursorρ
    have hPrefixυ : LabelBoolGatePrefixes P
        (boundaryReference N M gates k 0)
          υ := by
      rcases hPrefixρ with ⟨hk, ha0, ha1⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [rSetup.frame_arr "label.kind"
          (by decide)]; exact hk
      · rw [rSetup.frame_arr "label.arg0"
          (by decide)]; exact ha0
      · rw [rSetup.frame_arr "label.arg1"
          (by decide)]; exact ha1
    obtain ⟨η, rRow, hPrefixη,
      hCursorη, _, hCoordη,
      hRawη, hinη, houtη⟩ :=
      (emitCorrectedBoundaryRow_spec
        C hM coordinate hB
        hUnaryInputs hCorrected
        he0B he1B heMB
        (by simpa only
          [unaryRawReference_typed C hM coordinate]
          using hOutputB)
        hb0B hb1B hb2B)
        υ ⟨hSlotLimitυ, hCursorυ,
          hPrefixυ, hPreparedυ,
          hRawυ⟩
    have eCoord :
        (Expr.var "unary.boundary.coordinate").evalB B η = some k := by
      have hCoord : η.vars "unary.boundary.coordinate" = k := hCoordη
      simpa only [hCoord] using
        (evalB_var (B := B) (σ := η)
          (x := "unary.boundary.coordinate")
          (by simpa only [hCoord] using
            hlt.trans hNB))
    have eNext :
        (Expr.add
          (.var "unary.boundary.coordinate")
          (.lit 1)).evalB B η =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eCoord
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hCoordη,
            Bop.apply_add] using
            (by omega : k + 1 < B)))
    let θ := η.setVar
      "unary.boundary.coordinate" (k + 1)
    have rIncrement : Run B
        (.assign "unary.boundary.coordinate"
          (.add
            (.var "unary.boundary.coordinate")
            (.lit 1)))
        η θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBody := rSetup.seq
      (rRow.seq rIncrement)
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rBody.frame_var
          "unary.boundary.coordinate.limit"
            (by decide)]
        exact hCoordLimitρ
      · rw [rBody.frame_var
          "unary.boundary.slot.limit"
            (by decide)]
        exact hSlotLimitρ
      · rw [rBody.frame_var
          "unary.decoderGateCount"
            (by decide)]
        exact hDecoderρ
      · rw [rBody.frame_var
          "unary.exactBase" (by decide)]
        exact hExactρ
      · rw [rBody.frame_var
          "unary.twiceM" (by decide)]
        exact hTwiceρ
      · rw [rBody.frame_var
          "unary.boundary.rawGateBase"
            (by decide)]
        exact hRawGateBaseρ
      · rw [rBody.frame_var
          "unary.rawBase" (by decide)]
        exact hRawBaseρ
      · simpa [θ, k,
          boundaryReference] using hCursorη
      · simpa [θ, k,
          boundaryReference,
          LabelBoolGatePrefixes]
          using hPrefixη
      · simpa [θ,
          RawSourceDescriptorArrays]
          using hRawη
      · simpa [θ, hinη, hinυ]
          using hinρ
      · simpa [θ, houtη, houtυ]
          using houtρ
    exact ⟨θ,
      by simpa [boundaryTableBody,
        rowCost] using rBody,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "unary.boundary.coordinate" ≤ N :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "unary.boundary.coordinate.limit" = N :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "unary.boundary.coordinate"
    "unary.boundary.coordinate.limit"
    I N (41 + rowCost + 4)
    hNB hle hcount hstep
  have hpre : I
      (σ.setVar "unary.boundary.coordinate" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hCoordLimitσ
    · simpa [Env.setVar] using hSlotLimitσ
    · simpa [Env.setVar] using hDecoderσ
    · simpa [Env.setVar] using hExactσ
    · simpa [Env.setVar] using hTwiceσ
    · simpa [Env.setVar] using hRawGateBaseσ
    · simpa [Env.setVar] using hRawBaseσ
    · simpa [Env.setVar,
        boundaryReference] using hCursorσ
    · simpa [Env.setVar,
        boundaryReference,
        LabelBoolGatePrefixes]
        using hPrefixσ
    · simpa [Env.setVar,
        RawSourceDescriptorArrays]
        using hRawσ
  obtain ⟨τ, hr, hIτ, hCoordτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, _, _, _, _, _, _,
      hCursorτ, hPrefixτ, hRawτ,
      hinτ, houtτ⟩
  have hEnd :
      boundaryReference N M gates N 0 =
        N * unaryDecoderGates M +
          gates + N * 4 := by
    simp [boundaryReference]
    omega
  have hFull : LabelBoolGateArrays P τ :=
    labelBoolGatePrefixes_finish P τ
      (by simpa [hCoordτ, hEnd,
        StrongSpernerCircuit.unaryRawGates]
        using hPrefixτ)
  exact ⟨τ,
    by simpa [emitCorrectedBoundaryTable,
      rowCost] using hr,
    hFull, hRawτ,
    by simpa [hCoordτ, hEnd]
      using hCursorτ,
    hCoordτ, hinτ, houtτ⟩

end StrongSpernerCorrectedBoundaryTableRAM
end FairDivision.FE.Hardness
