import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryBitCountSetupRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryDecoderCircuit
import Mathlib.Tactic

/-!
# Fixed physical arithmetic for unary decoder gate counts

The public M and its physically computed bit length determine the
threshold, exact-count, and output-bit blocks. A fixed eight-assignment
RAM command computes the exact gate count used by the corrected label
stage.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerDecoderCountSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

private def v (s : String) : Expr := .var s
private def c (n : ℕ) : Expr := .lit n

def setupDecoderGateCounts : Com :=
  .seq (.assign "unary.mPlusOne"
      (.add (v "source.M") (c 1)))
    (.seq (.assign "unary.mSquare"
        (.mul (v "unary.mPlusOne")
          (v "unary.mPlusOne")))
      (.seq (.assign "unary.twiceSquare"
          (.mul (c 2) (v "unary.mSquare")))
        (.seq (.assign "unary.threshold"
            (.add (v "source.M")
              (v "unary.twiceSquare")))
          (.seq (.assign "unary.exact"
              (.mul (c 2) (v "unary.mPlusOne")))
            (.seq (.assign "unary.bitBlock"
                (.mul (v "unary.bitCount")
                  (v "unary.mPlusOne")))
              (.seq (.assign "unary.decoderGateCount"
                  (.add
                    (.add (v "unary.threshold")
                      (v "unary.exact"))
                    (v "unary.bitBlock")))
                (.seq (.assign "unary.exactBase"
                    (v "unary.threshold"))
                  (.assign "label.gate.count"
                    (v "unary.decoderGateCount")))))))))

/-- Every intermediate arithmetic value is explicitly bounded. A
later overall word-size lemma can discharge these bounds uniformly. -/
theorem setupDecoderGateCounts_run
    (B M : ℕ) (σ : Env)
    (hB : 2 < B)
    (hMB : M < B)
    (hOne : M + 1 < B)
    (hSquare : (M + 1) * (M + 1) < B)
    (hTwiceSquare :
      2 * ((M + 1) * (M + 1)) < B)
    (hThreshold : unaryDecoderThresholdGates M < B)
    (hExact : unaryDecoderExactGates M < B)
    (hBitCount : Nat.size M < B)
    (hBitBlock : Nat.size M * (M + 1) < B)
    (hThresholdExact :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M < B)
    (hDecoder : unaryDecoderGates M < B)
    (hMσ : σ.vars "source.M" = M)
    (hBitsσ : σ.vars "unary.bitCount" = Nat.size M) :
    ∃ τ, Run B setupDecoderGateCounts σ τ 36 ∧
      τ.vars "unary.exactBase" =
        unaryDecoderThresholdGates M ∧
      τ.vars "unary.decoderGateCount" =
        unaryDecoderGates M ∧
      τ.vars "label.gate.count" =
        unaryDecoderGates M ∧
      τ.vars "unary.bitCount" = Nat.size M ∧
      τ.vars "source.M" = M := by
  have eM : (v "source.M").evalB B σ =
      some M := by
    simpa [v, hMσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.M")
        (by simpa [hMσ] using hMB))
  have eOne : (c 1).evalB B σ =
      some 1 := evalB_lit (by omega)
  have ePlus :
      (Expr.add (v "source.M") (c 1)).evalB B σ =
        some (M + 1) := by
    simpa [Bop.apply_add] using
      (evalB_bin (op := .add) eM eOne hOne)
  let σ₁ := σ.setVar "unary.mPlusOne" (M + 1)
  have rPlus : Run B
      (.assign "unary.mPlusOne"
        (.add (v "source.M") (c 1)))
      σ σ₁ 4 := by
    simpa [σ₁, v, c, Expr.size] using
      (Run.assign ePlus)
  have ePlus₁ : (v "unary.mPlusOne").evalB B σ₁ =
      some (M + 1) := by
    apply evalB_var
    simpa [σ₁] using hOne
  have eSquare :
      (Expr.mul (v "unary.mPlusOne")
        (v "unary.mPlusOne")).evalB B σ₁ =
          some ((M + 1) * (M + 1)) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) ePlus₁ ePlus₁ hSquare)
  let σ₂ := σ₁.setVar "unary.mSquare"
    ((M + 1) * (M + 1))
  have rSquare : Run B
      (.assign "unary.mSquare"
        (.mul (v "unary.mPlusOne")
          (v "unary.mPlusOne")))
      σ₁ σ₂ 4 := by
    simpa [σ₂, v, Expr.size] using
      (Run.assign eSquare)
  have eTwo : (c 2).evalB B σ₂ =
      some 2 := evalB_lit (by omega)
  have eSquare₂ : (v "unary.mSquare").evalB B σ₂ =
      some ((M + 1) * (M + 1)) := by
    apply evalB_var
    simpa [σ₂] using hSquare
  have eTwice :
      (Expr.mul (c 2) (v "unary.mSquare")).evalB B σ₂ =
        some (2 * ((M + 1) * (M + 1))) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) eTwo eSquare₂ hTwiceSquare)
  let σ₃ := σ₂.setVar "unary.twiceSquare"
    (2 * ((M + 1) * (M + 1)))
  have rTwice : Run B
      (.assign "unary.twiceSquare"
        (.mul (c 2) (v "unary.mSquare")))
      σ₂ σ₃ 4 := by
    simpa [σ₃, c, v, Expr.size] using
      (Run.assign eTwice)
  have eM₃ : (v "source.M").evalB B σ₃ =
      some M := by
    have hM₃ : σ₃.vars "source.M" = M := by
      simpa [σ₃, σ₂, σ₁, Env.setVar] using hMσ
    simpa only [v, hM₃] using
      (evalB_var (B := B) (σ := σ₃) (x := "source.M")
        (by simpa only [hM₃] using hMB))
  have eTwice₃ : (v "unary.twiceSquare").evalB B σ₃ =
      some (2 * ((M + 1) * (M + 1))) := by
    apply evalB_var
    simpa [σ₃] using hTwiceSquare
  have hThresholdTwo :
      M + 2 * ((M + 1) * (M + 1)) < B := by
    simpa [unaryDecoderThresholdGates,
      Nat.mul_comm] using hThreshold
  have eThreshold :
      (Expr.add (v "source.M")
        (v "unary.twiceSquare")).evalB B σ₃ =
          some (unaryDecoderThresholdGates M) := by
    simpa only [unaryDecoderThresholdGates, Bop.apply_add,
      Nat.mul_comm 2 ((M + 1) * (M + 1))] using
      (evalB_bin (op := .add) eM₃ eTwice₃ hThresholdTwo)
  let σ₄ := σ₃.setVar "unary.threshold"
    (unaryDecoderThresholdGates M)
  have rThreshold : Run B
      (.assign "unary.threshold"
        (.add (v "source.M")
          (v "unary.twiceSquare")))
      σ₃ σ₄ 4 := by
    simpa [σ₄, v, Expr.size] using
      (Run.assign eThreshold)
  have eTwo₄ : (c 2).evalB B σ₄ =
      some 2 := evalB_lit (by omega)
  have ePlus₄ : (v "unary.mPlusOne").evalB B σ₄ =
      some (M + 1) := by
    apply evalB_var
    simpa [σ₄, σ₃, σ₂, σ₁] using hOne
  have hExactTwo : 2 * (M + 1) < B := by
    simpa [unaryDecoderExactGates,
      Nat.mul_comm] using hExact
  have eExact :
      (Expr.mul (c 2) (v "unary.mPlusOne")).evalB B σ₄ =
        some (unaryDecoderExactGates M) := by
    simpa [unaryDecoderExactGates,
      Nat.mul_comm, Bop.apply_mul]
      using (evalB_bin (op := .mul) eTwo₄ ePlus₄ hExactTwo)
  let σ₅ := σ₄.setVar "unary.exact"
    (unaryDecoderExactGates M)
  have rExact : Run B
      (.assign "unary.exact"
        (.mul (c 2) (v "unary.mPlusOne")))
      σ₄ σ₅ 4 := by
    simpa [σ₅, c, v, Expr.size] using
      (Run.assign eExact)
  have eBits₅ : (v "unary.bitCount").evalB B σ₅ =
      some (Nat.size M) := by
    have hBits₅ : σ₅.vars "unary.bitCount" = Nat.size M := by
      simpa [σ₅, σ₄, σ₃, σ₂, σ₁, Env.setVar] using hBitsσ
    simpa only [v, hBits₅] using
      (evalB_var (B := B) (σ := σ₅) (x := "unary.bitCount")
        (by simpa only [hBits₅] using hBitCount))
  have ePlus₅ : (v "unary.mPlusOne").evalB B σ₅ =
      some (M + 1) := by
    apply evalB_var
    simpa [σ₅, σ₄, σ₃, σ₂, σ₁]
      using hOne
  have eBitBlock :
      (Expr.mul (v "unary.bitCount")
        (v "unary.mPlusOne")).evalB B σ₅ =
          some (Nat.size M * (M + 1)) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) eBits₅ ePlus₅ hBitBlock)
  let σ₆ := σ₅.setVar "unary.bitBlock"
    (Nat.size M * (M + 1))
  have rBitBlock : Run B
      (.assign "unary.bitBlock"
        (.mul (v "unary.bitCount")
          (v "unary.mPlusOne")))
      σ₅ σ₆ 4 := by
    simpa [σ₆, v, Expr.size] using
      (Run.assign eBitBlock)
  have eThreshold₆ : (v "unary.threshold").evalB B σ₆ =
      some (unaryDecoderThresholdGates M) := by
    apply evalB_var
    simpa [σ₆, σ₅, σ₄] using hThreshold
  have eExact₆ : (v "unary.exact").evalB B σ₆ =
      some (unaryDecoderExactGates M) := by
    apply evalB_var
    simpa [σ₆, σ₅] using hExact
  have eSum :
      (Expr.add (v "unary.threshold")
        (v "unary.exact")).evalB B σ₆ =
          some (unaryDecoderThresholdGates M +
            unaryDecoderExactGates M) := by
    simpa [Bop.apply_add] using
      (evalB_bin (op := .add) eThreshold₆ eExact₆
        hThresholdExact)
  have eBitBlock₆ : (v "unary.bitBlock").evalB B σ₆ =
      some (Nat.size M * (M + 1)) := by
    apply evalB_var
    simpa [σ₆] using hBitBlock
  have eDecoder :
      (Expr.add
        (.add (v "unary.threshold")
          (v "unary.exact"))
        (v "unary.bitBlock")).evalB B σ₆ =
          some (unaryDecoderGates M) := by
    simpa [unaryDecoderGates,
      Bop.apply_add] using
      (evalB_bin (op := .add) eSum eBitBlock₆ hDecoder)
  let σ₇ := σ₆.setVar "unary.decoderGateCount"
    (unaryDecoderGates M)
  have rDecoder : Run B
      (.assign "unary.decoderGateCount"
        (.add
          (.add (v "unary.threshold")
            (v "unary.exact"))
          (v "unary.bitBlock")))
      σ₆ σ₇ 6 := by
    simpa [σ₇, v, Expr.size] using
      (Run.assign eDecoder)
  have eThreshold₇ : (v "unary.threshold").evalB B σ₇ =
      some (unaryDecoderThresholdGates M) := by
    apply evalB_var
    simpa [σ₇, σ₆, σ₅, σ₄] using
      hThreshold
  let σ₈ := σ₇.setVar "unary.exactBase"
    (unaryDecoderThresholdGates M)
  have rBase : Run B
      (.assign "unary.exactBase"
        (v "unary.threshold"))
      σ₇ σ₈ 2 := by
    simpa [σ₈, v, Expr.size] using
      (Run.assign eThreshold₇)
  have eDecoder₈ :
      (v "unary.decoderGateCount").evalB B σ₈ =
        some (unaryDecoderGates M) := by
    apply evalB_var
    simpa [σ₈, σ₇] using hDecoder
  let τ := σ₈.setVar "label.gate.count"
    (unaryDecoderGates M)
  have rLabel : Run B
      (.assign "label.gate.count"
        (v "unary.decoderGateCount"))
      σ₈ τ 2 := by
    simpa [τ, v, Expr.size] using
      (Run.assign eDecoder₈)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have rRaw : Run B setupDecoderGateCounts
        σ τ 34 := by
      simpa [setupDecoderGateCounts,
        Nat.add_assoc] using
        rPlus.seq (rSquare.seq (rTwice.seq
          (rThreshold.seq (rExact.seq
            (rBitBlock.seq (rDecoder.seq
              (rBase.seq rLabel)))))))
    exact rRaw.mono (by omega)
  all_goals simp [τ, σ₈, σ₇, σ₆,
    σ₅, σ₄, σ₃, σ₂, σ₁,
    hMσ, hBitsσ]

end StrongSpernerDecoderCountSetupRAM
end FairDivision.FE.Hardness
