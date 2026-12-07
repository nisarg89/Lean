import Algorithms.Complexity.StrongSperner.Geometry.HardnessStrongSpernerBoundaryBlockRefsRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawDescriptorFinish
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Physical raw-label output address for one boundary block

The public source output table gives the original label gate index.
The fixed command reads it and adds the parallel decoder prefix
length, obtaining the raw unary-label output reference used by
boundary gate slot two.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoundaryRawOutputRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawDescriptorFinish
open StrongSpernerRawOutputRAM
open StrongSpernerCorrectedBoundaryNumeric

def prepareBoundaryRawOutput : Com :=
  .seq
    (.assign "unary.boundary.rawIndex"
      (.get "raw.output"
        (.var "unary.boundary.coordinate")))
    (.assign "unary.boundary.rawOutput"
      (.add (.var "unary.rawBase")
        (.var "unary.boundary.rawIndex")))

theorem prepareBoundaryRawOutput_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N)
    (hNB : N < B)
    (hGatesB : gates < B)
    (hRawBaseB : N * unaryDecoderGates M < B)
    (hOutputB :
      N * unaryDecoderGates M +
        (C.circuit.output coordinate).val < B) :
    Spec B
      (fun σ =>
        RawSourceDescriptorArrays C σ ∧
        σ.vars "unary.boundary.coordinate" =
          coordinate.val ∧
        σ.vars "unary.rawBase" =
          N * unaryDecoderGates M)
      prepareBoundaryRawOutput
      (fun σ τ =>
        RawSourceDescriptorArrays C τ ∧
        τ.vars "unary.boundary.rawOutput" =
          (C.unaryRawRef hM coordinate).val ∧
        τ.vars "unary.boundary.coordinate" =
          coordinate.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      7 := by
  intro σ ⟨hRawσ, hCoordσ, hBaseσ⟩
  let index := (C.circuit.output coordinate).val
  have hOutputArray := hRawσ.2.2.2
  have eCoordinate :
      (Expr.var "unary.boundary.coordinate").evalB B σ =
          some coordinate.val := by
    simpa [hCoordσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "unary.boundary.coordinate")
        (by simpa [hCoordσ] using
          coordinate.isLt.trans hNB))
  have hCell :
      (σ.arrs "raw.output")[coordinate.val]? = some index := by
    rw [hOutputArray]
    simp [outputAddressWords, index, List.getElem?_ofFn, coordinate.isLt]
  have eIndex :
      (Expr.get "raw.output"
        (.var "unary.boundary.coordinate")).evalB B σ = some index :=
    evalB_get eCoordinate hCell
      ((C.circuit.output coordinate).isLt.trans
        hGatesB)
  let υ := σ.setVar
    "unary.boundary.rawIndex" index
  have rIndex : Run B
      (.assign "unary.boundary.rawIndex"
        (.get "raw.output"
          (.var "unary.boundary.coordinate")))
      σ υ 3 := by
    simpa [υ, Expr.size] using
      Run.assign eIndex
  have eBase :
      (Expr.var "unary.rawBase").evalB B υ =
          some (N * unaryDecoderGates M) := by
    have hval : υ.vars "unary.rawBase" =
        N * unaryDecoderGates M := by
      simp [υ, hBaseσ]
    simpa [hval] using
      (evalB_var (B := B) (σ := υ)
        (x := "unary.rawBase")
        (by simpa [hval] using hRawBaseB))
  have hIndexB : index < B :=
    (C.circuit.output coordinate).isLt.trans hGatesB
  have eRawIndex :
      (Expr.var "unary.boundary.rawIndex").evalB B υ = some index := by
    simpa [υ] using
      (evalB_var (B := B) (σ := υ)
        (x := "unary.boundary.rawIndex")
        (by simpa [υ] using hIndexB))
  have eOutput :
      (Expr.add (.var "unary.rawBase")
        (.var "unary.boundary.rawIndex")).evalB B υ =
          some (N * unaryDecoderGates M + index) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eBase eRawIndex
        (by simpa [index, Bop.apply_add]
          using hOutputB))
  let τ := υ.setVar
    "unary.boundary.rawOutput"
    (N * unaryDecoderGates M + index)
  have rOutput : Run B
      (.assign "unary.boundary.rawOutput"
        (.add (.var "unary.rawBase")
          (.var "unary.boundary.rawIndex")))
      υ τ 4 := by
    simpa [τ, Expr.size] using
      Run.assign eOutput
  exact ⟨τ,
    by simpa [prepareBoundaryRawOutput]
      using rIndex.seq rOutput,
    by simpa [τ, υ,
      RawSourceDescriptorArrays]
      using hRawσ,
    by simp [τ, index,
      unaryRawReference_typed C hM
        coordinate],
    by simp [τ, υ, hCoordσ],
    by simp [τ, υ],
    by simp [τ, υ]⟩

end StrongSpernerBoundaryRawOutputRAM
end FairDivision.FE.Hardness
