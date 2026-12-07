import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryDecoderCircuit
import Lax808846Proofs.Spec
import Mathlib.Tactic

/-!
# Fixed address calculator for an output-bit OR-chain gate

After `extractUnaryOutputBit`, the scalar `unary.coord` is
`count-1`.  This command computes the exact-count gate address and
the previous OR-chain address with fixed RAM arithmetic.  The latter
address is unused in the first-cell branch.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryOutputAddressRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def prepareUnaryOutputAddresses : Com :=
  .seq
    (.assign "unary.twiceCount"
      (.mul (.lit 2) (.var "unary.count")))
    (.seq
      (.assign "unary.exactGate"
        (.add
          (.add (.var "unary.exactBase")
            (.var "unary.twiceCount"))
          (.lit 1)))
      (.seq
        (.assign "unary.bitStride"
          (.mul (.var "unary.rowStride")
            (.var "unary.bit")))
        (.assign "unary.previous"
          (.add
            (.add (.var "unary.outputBase")
              (.var "unary.bitStride"))
            (.var "unary.coord")))))

private theorem evalVar
    {B : ℕ} (σ : Env) (x : String) (v : ℕ)
    (hv : v < B) (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hv))

private theorem evalAdd
    {B : ℕ} (σ : Env) (x y : String)
    (a b : ℕ) (ha : a < B) (hb : b < B)
    (hab : a + b < B)
    (hx : σ.vars x = a)
    (hy : σ.vars y = b) :
    (Expr.add (.var x) (.var y)).evalB B σ =
      some (a + b) := by
  simpa only [Bop.apply_add] using
    (evalB_bin (op := .add) (evalVar σ x a ha hx)
      (evalVar σ y b hb hy)
      (by simpa only [hx, hy, Bop.apply_add]
        using hab))

theorem prepareUnaryOutputAddresses_spec
    (B count bit M : ℕ)
    (hB : 2 < B)
    (hCountB : count < B)
    (hBitB : bit < B)
    (hExactBaseB : unaryDecoderThresholdGates M < B)
    (hOutputBaseB :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M < B)
    (hStrideB : M + 1 < B)
    (hTwiceB : 2 * count < B)
    (hExactSumB :
      unaryDecoderThresholdGates M +
        2 * count < B)
    (hExactGateB :
      unaryDecoderThresholdGates M +
        2 * count + 1 < B)
    (hBitStrideB : (M + 1) * bit < B)
    (hPreviousSumB :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M +
        (M + 1) * bit < B)
    (hPreviousB :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M +
        (M + 1) * bit + (count - 1) < B) :
    Spec B
      (fun σ =>
        σ.vars "unary.count" = count ∧
        σ.vars "unary.bit" = bit ∧
        σ.vars "unary.coord" = count - 1 ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        σ.vars "unary.outputBase" =
          unaryDecoderThresholdGates M +
            unaryDecoderExactGates M ∧
        σ.vars "unary.rowStride" = M + 1)
      prepareUnaryOutputAddresses
      (fun σ τ =>
        τ.vars "unary.exactGate" =
          unaryDecoderThresholdGates M +
            2 * count + 1 ∧
        τ.vars "unary.previous" =
          unaryDecoderThresholdGates M +
            unaryDecoderExactGates M +
            (M + 1) * bit + (count - 1) ∧
        τ.vars "unary.count" = count ∧
        τ.vars "unary.bit" = bit ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      20 := by
  intro σ ⟨hCountσ, hBitσ,
    hCoordσ, hExactσ,
    hOutputσ, hStrideσ⟩
  let twice := 2 * count
  let exactBase := unaryDecoderThresholdGates M
  let outputBase := exactBase + unaryDecoderExactGates M
  let bitStride := (M + 1) * bit
  let previous := outputBase + bitStride + (count - 1)
  have eTwice :
      (Expr.mul (.lit 2) (.var "unary.count")).evalB B σ = some twice := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul)
        (evalB_lit (by omega : 2 < B))
        (evalVar σ "unary.count" count
          hCountB hCountσ)
        (by simpa only [hCountσ,
          Bop.apply_mul] using hTwiceB))
  let σ1 := σ.setVar "unary.twiceCount" twice
  have rTwice : Run B
      (.assign "unary.twiceCount"
        (.mul (.lit 2) (.var "unary.count")))
      σ σ1 4 := by
    simpa [σ1, Expr.size] using
      Run.assign eTwice
  have eExactSum :
      (Expr.add (.var "unary.exactBase")
        (.var "unary.twiceCount")).evalB B σ1 =
          some (exactBase + twice) :=
    evalAdd σ1 "unary.exactBase"
      "unary.twiceCount" exactBase twice
      hExactBaseB hTwiceB hExactSumB
      (by simp [σ1, hExactσ, exactBase])
      (by simp [σ1, twice])
  have eExactGate :
      (Expr.add
        (.add (.var "unary.exactBase")
          (.var "unary.twiceCount"))
        (.lit 1)).evalB B σ1 =
          some (exactBase + twice + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eExactSum
        (evalB_lit (by omega : 1 < B))
        (by simpa only [Bop.apply_add]
          using hExactGateB))
  let σ2 := σ1.setVar "unary.exactGate"
    (exactBase + twice + 1)
  have rExact : Run B
      (.assign "unary.exactGate"
        (.add
          (.add (.var "unary.exactBase")
            (.var "unary.twiceCount"))
          (.lit 1)))
      σ1 σ2 6 := by
    simpa [σ2, Expr.size] using
      Run.assign eExactGate
  have eBitStride :
      (Expr.mul (.var "unary.rowStride")
        (.var "unary.bit")).evalB B σ2 =
          some bitStride := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul)
        (evalVar σ2 "unary.rowStride"
          (M + 1) hStrideB
          (by simp [σ2, σ1, hStrideσ]))
        (evalVar σ2 "unary.bit" bit
          hBitB (by simp [σ2, σ1, hBitσ]))
        (by simpa only [Bop.apply_mul]
          using hBitStrideB))
  let σ3 := σ2.setVar "unary.bitStride"
    bitStride
  have rStride : Run B
      (.assign "unary.bitStride"
        (.mul (.var "unary.rowStride")
          (.var "unary.bit")))
      σ2 σ3 4 := by
    simpa [σ3, Expr.size] using
      Run.assign eBitStride
  have ePreviousSum :
      (Expr.add (.var "unary.outputBase")
        (.var "unary.bitStride")).evalB B σ3 =
          some (outputBase + bitStride) :=
    evalAdd σ3 "unary.outputBase"
      "unary.bitStride" outputBase bitStride
      hOutputBaseB hBitStrideB
      hPreviousSumB
      (by simp [σ3, σ2, σ1,
        outputBase, exactBase, hOutputσ])
      (by simp [σ3, bitStride])
  have eCoord :
      (Expr.var "unary.coord").evalB B σ3 =
        some (count - 1) :=
    evalVar σ3 "unary.coord" (count - 1)
      (by omega)
      (by simp [σ3, σ2, σ1, hCoordσ])
  have ePrevious :
      (Expr.add
        (.add (.var "unary.outputBase")
          (.var "unary.bitStride"))
        (.var "unary.coord")).evalB B σ3 =
          some previous := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) ePreviousSum eCoord
        (by simpa only [Bop.apply_add]
          using hPreviousB))
  let τ := σ3.setVar "unary.previous" previous
  have rPrevious : Run B
      (.assign "unary.previous"
        (.add
          (.add (.var "unary.outputBase")
            (.var "unary.bitStride"))
          (.var "unary.coord")))
      σ3 τ 6 := by
    simpa [τ, Expr.size] using
      Run.assign ePrevious
  exact ⟨τ,
    by simpa [prepareUnaryOutputAddresses]
      using rTwice.seq (rExact.seq
        (rStride.seq rPrevious)),
    by simp [τ, σ3, σ2, σ1,
      exactBase, twice],
    by simp [τ, previous,
      outputBase, exactBase,
      bitStride],
    by simp [τ, σ3, σ2, σ1,
      hCountσ],
    by simp [τ, σ3, σ2, σ1,
      hBitσ],
    by simp [τ, σ3, σ2, σ1],
    by simp [τ, σ3, σ2, σ1],
    by simp [τ, σ3, σ2, σ1]⟩

end StrongSpernerUnaryOutputAddressRAM
end FairDivision.FE.Hardness
