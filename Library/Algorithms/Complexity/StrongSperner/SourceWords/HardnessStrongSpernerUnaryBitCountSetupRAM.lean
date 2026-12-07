import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperCountsSetupRAM
import Lax109476Proofs.RamBitLength
import Mathlib.Tactic

/-!
# Fixed physical bit-length setup for the unary label decoder

The imported proved RAM bit-length program repeatedly halves the
parsed public M. Its resulting counter is copied into the two unary
decoder registers. This reuses arithmetic proof source and does not
assume an oracle for `Nat.size`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryBitCountSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamBitLength

/-- Input M is held in `source.M`; the `bits.*` working registers are
private to the bit-length phase. -/
def setupUnaryBitCount : Com :=
  .seq (.assign "bits.v" (.var "source.M"))
    (.seq bitLength
      (.seq (.assign "unary.bit.limit"
          (.var "bits.k"))
        (.assign "unary.bitCount"
          (.var "bits.k"))))

theorem setupUnaryBitCount_run
    (B M : ℕ) (σ : Env)
    (hB : 2 < B)
    (hMB : M < B)
    (hSourceM : σ.vars "source.M" = M) :
    ∃ τ, Run B setupUnaryBitCount σ τ
        (12 * Nat.size M + 12) ∧
      τ.vars "source.M" = M ∧
      τ.vars "unary.bit.limit" = Nat.size M ∧
      τ.vars "unary.bitCount" = Nat.size M := by
  have eM :
      (Expr.var "source.M").evalB B σ =
        some M := by
    simpa [hSourceM] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.M")
        (by simpa [hSourceM] using hMB))
  let σ₁ := σ.setVar "bits.v" M
  have rCopy : Run B
      (.assign "bits.v" (.var "source.M"))
      σ σ₁ 2 := by
    simpa [σ₁, Expr.size] using
      (Run.assign eM)
  obtain ⟨υ, rBits, hZeroυ, hSizeυ⟩ :=
    (bitLength_spec B M hB hMB)
      σ₁ (by simp [σ₁])
  have hSizeB : Nat.size M < B := by
    have hle : Nat.size M ≤ M :=
      Lax109476Proofs.RationalSizeBounds.size_le_self M
    omega
  have eSizeυ :
      (Expr.var "bits.k").evalB B υ =
        some (Nat.size M) := by
    simpa [hSizeυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "bits.k")
        (by simpa [hSizeυ] using hSizeB))
  let υ₁ := υ.setVar "unary.bit.limit"
    (Nat.size M)
  have rLimit : Run B
      (.assign "unary.bit.limit"
        (.var "bits.k"))
      υ υ₁ 2 := by
    simpa [υ₁, Expr.size] using
      (Run.assign eSizeυ)
  have eSizeυ₁ :
      (Expr.var "bits.k").evalB B υ₁ =
        some (Nat.size M) := by
    have hSizeυ₁ : υ₁.vars "bits.k" = Nat.size M := by
      simpa [υ₁, Env.setVar] using hSizeυ
    simpa only [hSizeυ₁] using
      (evalB_var (B := B) (σ := υ₁) (x := "bits.k")
        (by simpa only [hSizeυ₁] using hSizeB))
  let τ := υ₁.setVar "unary.bitCount"
    (Nat.size M)
  have rCount : Run B
      (.assign "unary.bitCount"
        (.var "bits.k"))
      υ₁ τ 2 := by
    simpa [τ, Expr.size] using
      (Run.assign eSizeυ₁)
  have hSourceσ₁ : σ₁.vars "source.M" = M := by
    simpa [σ₁] using hSourceM
  have hSourceυ : υ.vars "source.M" = M := by
    rw [rBits.frame_var
      "source.M" (by decide)]
    exact hSourceσ₁
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · simpa only [setupUnaryBitCount] using
      (rCopy.seq (rBits.seq (rLimit.seq rCount))).mono (by omega)
  · simpa [τ, υ₁] using hSourceυ
  · simp [τ, υ₁]
  · simp [τ]

end StrongSpernerUnaryBitCountSetupRAM
end FairDivision.FE.Hardness
