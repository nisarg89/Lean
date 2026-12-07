import Algorithms.Complexity.StrongSperner.Geometry.HardnessStrongSpernerBoundaryExactRefsRAM
import Algorithms.Complexity.StrongSperner.Geometry.HardnessStrongSpernerBoundaryBlockRefsRAM
import Algorithms.Complexity.StrongSperner.Geometry.HardnessStrongSpernerBoundaryRawOutputRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedBoundaryRowRAM
import Mathlib.Tactic

/-!
# Full fixed address setup for one boundary-correction block

The command computes exact-count references, three prior boundary
slot addresses, and the shifted raw label output.  These are the
inputs to the fixed four-gate row writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoundaryCoordinateSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBoundaryExactRefsRAM
open StrongSpernerBoundaryBlockRefsRAM
open StrongSpernerBoundaryRawOutputRAM
open StrongSpernerCorrectedBoundaryNumeric
open StrongSpernerCorrectedBoundaryRowRAM
open StrongSpernerRawDescriptorFinish

def prepareBoundaryCoordinate : Com :=
  .seq prepareBoundaryExactRefs
    (.seq prepareBoundaryBlockRefs
      prepareBoundaryRawOutput)

theorem prepareBoundaryCoordinate_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N)
    (hB : 9 < B)
    (hNB : N < B)
    (hGatesB : gates < B)
    (hDecoderB : unaryDecoderGates M < B)
    (hExactBaseB :
      unaryDecoderThresholdGates M < B)
    (hTwiceMB : 2 * M < B)
    (hCoordBaseB :
      unaryDecoderGates M * coordinate.val < B)
    (hExactSumB :
      unaryDecoderGates M * coordinate.val +
        unaryDecoderThresholdGates M < B)
    (hExact0 : exactReference N M 0
      coordinate.val < B)
    (hExact1 : exactReference N M 1
      coordinate.val < B)
    (hExactM : exactReference N M M
      coordinate.val < B)
    (hRawBaseB : N * unaryDecoderGates M < B)
    (hRawGateBaseB :
      N * unaryDecoderGates M + gates < B)
    (hFourB : 4 * coordinate.val < B)
    (hBase0 : boundaryReference
      N M gates coordinate.val 0 < B)
    (hBase1 : boundaryReference
      N M gates coordinate.val 1 < B)
    (hBase2 : boundaryReference
      N M gates coordinate.val 2 < B)
    (hOutputB :
      N * unaryDecoderGates M +
        (C.circuit.output coordinate).val < B) :
    Spec B
      (fun σ =>
        RawSourceDescriptorArrays C σ ∧
        σ.vars "unary.boundary.coordinate" =
          coordinate.val ∧
        σ.vars "unary.decoderGateCount" =
          unaryDecoderGates M ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        σ.vars "unary.twiceM" = 2 * M ∧
        σ.vars "unary.boundary.rawGateBase" =
          N * unaryDecoderGates M + gates ∧
        σ.vars "unary.rawBase" =
          N * unaryDecoderGates M)
      prepareBoundaryCoordinate
      (fun σ τ =>
        Prepared C hM coordinate τ ∧
        RawSourceDescriptorArrays C τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      41 := by
  intro σ ⟨hRawσ, hCoordσ,
    hDecoderσ, hExactσ,
    hTwiceσ, hRawGateBaseσ,
    hRawBaseσ⟩
  obtain ⟨υ, rExact, he0υ,
    he1υ, heMυ, hCoordυ,
    hArrυ, hinυ, houtυ⟩ :=
    (prepareBoundaryExactRefs_spec
      N M coordinate.val B
      (by omega) hDecoderB
      (coordinate.isLt.trans hNB)
      hExactBaseB hTwiceMB
      hCoordBaseB hExactSumB
      hExact0 hExact1 hExactM)
      σ ⟨hCoordσ, hDecoderσ,
        hExactσ, hTwiceσ⟩
  have hRawυ : RawSourceDescriptorArrays
      C υ := by
    simpa [RawSourceDescriptorArrays,
      hArrυ] using hRawσ
  have hRawGateBaseυ :
      υ.vars "unary.boundary.rawGateBase" =
        N * unaryDecoderGates M + gates := by
    rw [rExact.frame_var
      "unary.boundary.rawGateBase"
        (by decide)]
    exact hRawGateBaseσ
  have hRawBaseυ :
      υ.vars "unary.rawBase" =
        N * unaryDecoderGates M := by
    rw [rExact.frame_var "unary.rawBase"
      (by decide)]
    exact hRawBaseσ
  obtain ⟨θ, rBlock, hb0θ,
    hb1θ, hb2θ, hCoordθ,
    hArrθ, hinθ, houtθ⟩ :=
    (prepareBoundaryBlockRefs_spec
      N M gates coordinate.val B
      (by omega)
      (coordinate.isLt.trans hNB)
      hRawGateBaseB hFourB
      hBase0 hBase1 hBase2)
      υ ⟨hCoordυ, hRawGateBaseυ⟩
  have he0θ :
      θ.vars "unary.boundary.exact0" =
        exactReference N M 0
          coordinate.val := by
    rw [rBlock.frame_var
      "unary.boundary.exact0" (by decide)]
    exact he0υ
  have he1θ :
      θ.vars "unary.boundary.exact1" =
        exactReference N M 1
          coordinate.val := by
    rw [rBlock.frame_var
      "unary.boundary.exact1" (by decide)]
    exact he1υ
  have heMθ :
      θ.vars "unary.boundary.exactM" =
        exactReference N M M
          coordinate.val := by
    rw [rBlock.frame_var
      "unary.boundary.exactM" (by decide)]
    exact heMυ
  have hRawθ : RawSourceDescriptorArrays
      C θ := by
    simpa [RawSourceDescriptorArrays,
      hArrθ] using hRawυ
  have hRawBaseθ :
      θ.vars "unary.rawBase" =
        N * unaryDecoderGates M := by
    rw [rBlock.frame_var "unary.rawBase"
      (by decide)]
    exact hRawBaseυ
  obtain ⟨τ, rOutput, hRawτ,
    hOutputτ, hCoordτ,
    hinτ, houtτ⟩ :=
    (prepareBoundaryRawOutput_spec
      C hM coordinate hNB
      hGatesB hRawBaseB
      hOutputB)
      θ ⟨hRawθ, hCoordθ,
        hRawBaseθ⟩
  have hPreparedτ : Prepared C hM
      coordinate τ := by
    refine ⟨hCoordτ, ?_, ?_, ?_,
      hOutputτ, ?_, ?_, ?_⟩
    · rw [rOutput.frame_var
        "unary.boundary.exact0" (by decide)]
      exact he0θ
    · rw [rOutput.frame_var
        "unary.boundary.exact1" (by decide)]
      exact he1θ
    · rw [rOutput.frame_var
        "unary.boundary.exactM" (by decide)]
      exact heMθ
    · rw [rOutput.frame_var
        "unary.boundary.base0" (by decide)]
      exact hb0θ
    · rw [rOutput.frame_var
        "unary.boundary.base1" (by decide)]
      exact hb1θ
    · rw [rOutput.frame_var
        "unary.boundary.base2" (by decide)]
      exact hb2θ
  exact ⟨τ,
    by simpa [prepareBoundaryCoordinate]
      using rExact.seq
        (rBlock.seq rOutput),
    hPreparedτ, hRawτ,
    by rw [hinτ, hinθ, hinυ],
    by rw [houtτ, houtθ, houtυ]⟩

end StrongSpernerBoundaryCoordinateSetupRAM
end FairDivision.FE.Hardness
