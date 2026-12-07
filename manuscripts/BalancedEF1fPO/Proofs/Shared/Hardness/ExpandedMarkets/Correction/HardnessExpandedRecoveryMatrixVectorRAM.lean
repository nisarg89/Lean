import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import Lax109476Proofs.RamCopy
import Lax109476Proofs.RamMatrixVector
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Reuse the imported exact matrix-vector program for recovery budgets

The library's matrix-vector routine uses fixed `ell.*` workspace names.
These adapters load the recovery matrix once and copy each requested
vector into that workspace.  All multiplication and arithmetic loops
are the existing library programs.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryMatrixVectorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RamMatrixVector
open Lax109476Proofs.RationalArithmeticBounds
open scoped Matrix

/-- Copy the retained source matrix to the imported arithmetic workspace. -/
def loadRecoveryMatrix : Com :=
  .seq (.assign "vec.n" (.var "fe.n2"))
    (.seq (Lax109476Proofs.RamCopy.copyRationalArray
      "fe.recovery.Y" "ell.shape")
      (.assign "vec.n" (.var "fe.n")))

theorem loadRecoveryMatrix_spec {n H : ℕ}
    (Y : Fin n → Fin n → ℚ) (B : ℕ)
    (hB : 1 < B) (hDim : n * n + n + 1 < B)
    (hHB : H < B) (hY : ∀ i g, Height (Y i g) H) :
    Spec B
      (fun σ => Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) σ ∧
        (σ.arrs "ell.shape.s").length = n * n ∧
        (σ.arrs "ell.shape.n").length = n * n ∧
        (σ.arrs "ell.shape.d").length = n * n ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.n2" = n * n)
      loadRecoveryMatrix
      (fun _ τ => MatrixRows "ell.shape" Y τ ∧
        Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) τ ∧
        τ.vars "vec.n" = n)
      (2 + (71 * (n * n) + 24) + 2) := by
  intro σ ⟨hSource, hS, hN, hD, hnσ, hn2σ⟩
  let υ := σ.setVar "vec.n" (n * n)
  have hSetSquare : Run B
      (.assign "vec.n" (.var "fe.n2")) σ υ 2 := by
    simpa [υ, Expr.size, hn2σ] using
      Run.assign (evalB_var (B := B) (σ := σ)
        (x := "fe.n2") (by rw [hn2σ]; omega))
  obtain ⟨θ, hCopy, hShape, hSourceθ, _⟩ :=
    (Lax109476Proofs.RamCopy.copyRationalArray_spec
      B (n * n) H "fe.recovery.Y" "ell.shape"
      (fun t : Fin (n * n) =>
        let ig := finProdFinEquiv.symm t
        Y ig.1 ig.2)
      hB (by omega) hHB
      (by intro t; exact hY (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
      υ ⟨by simpa [υ, Represents, RationalMatrixRows.flat] using hSource,
        by simpa [υ] using hS, by simpa [υ] using hN,
        by simpa [υ] using hD, by simp [υ]⟩
  have hnθ : θ.vars "fe.n" = n :=
    ((hSetSquare.seq hCopy).frame_var _ (by decide)).trans hnσ
  let τ := θ.setVar "vec.n" n
  have hSetN : Run B (.assign "vec.n" (.var "fe.n")) θ τ 2 := by
    simpa [τ, Expr.size, hnθ] using
      Run.assign (evalB_var (B := B) (σ := θ)
        (x := "fe.n") (by rw [hnθ]; omega))
  refine ⟨τ, ?_, ?_, ?_, by simp [τ]⟩
  · simpa only [loadRecoveryMatrix, Nat.add_assoc] using hSetSquare.seq (hCopy.seq hSetN)
  · apply RationalMatrixRows.matrixRows_of_represents _ Y τ
    simpa [τ, Represents, RationalMatrixRows.flat] using hShape
  · simpa [τ, Represents, RationalMatrixRows.flat] using hSourceθ

/-- Load a vector and apply the already proved matrix-vector routine. -/
def applyRecoveryVector (source : String) : Com :=
  .seq (Lax109476Proofs.RamCopy.copyRationalArray source "ell.normal")
    ellipsoidMulVecInitialized

/-- The adapter contains no new multiplication algorithm or arithmetic
correctness theorem. -/
theorem applyRecoveryVector_spec {n H : ℕ}
    (Y : Fin n → Fin n → ℚ) (v : Fin n → ℚ)
    (source : String) (B : ℕ)
    (hH : 1 ≤ H)
    (hY : ∀ i g, Height (Y i g) H)
    (hv : ∀ g, Height (v g) H)
    (hDim : n + n + n * n + 1 < B)
    (hArithmetic : 2 * (cap n H) ^ 2 + 3 < B)
    (hSource : Lax109476Proofs.RamCopy.Disjoint source "ell.normal") :
    Spec B
      (fun σ => MatrixRows "ell.shape" Y σ ∧
        Represents source (List.ofFn v) σ ∧
        (σ.arrs "ell.normal.s").length = n ∧
        (σ.arrs "ell.normal.n").length = n ∧
        (σ.arrs "ell.normal.d").length = n ∧
        (σ.arrs "ell.u.s").length = n ∧
        (σ.arrs "ell.u.n").length = n ∧
        (σ.arrs "ell.u.d").length = n ∧
        σ.vars "vec.n" = n)
      (applyRecoveryVector source)
      (fun _ τ => Represents "ell.u" (List.ofFn (Y *ᵥ v)) τ ∧
        MatrixRows "ell.shape" Y τ ∧ τ.vars "vec.n" = n)
      ((71 * n + 24) + (33 * n + 18 +
        (((4 + ((144 * (cap n H).size + 216 + 4) * n + 12) + 21 + 4) + 4) * n + 8))) := by
  have hB : 1 < B := by nlinarith
  have hHB : H < B := by
    have hcap := (cap_ge n H hH).2
    nlinarith
  intro σ ⟨hMatrix, hVector, hNS, hNN, hND, hUS, hUN, hUD, hCount⟩
  obtain ⟨υ, hCopy, hNormal, _, hCountυ⟩ :=
    (Lax109476Proofs.RamCopy.copyRationalArray_spec
      B n H source "ell.normal" v hB (by omega) hHB hv hSource)
      σ ⟨hVector, hNS, hNN, hND, hCount⟩
  have hWrites : (Lax109476Proofs.RamCopy.copyRationalArray source "ell.normal").warrs =
      (Lax109476Proofs.RamCopy.copyRationalArray "" "ell.normal").warrs := rfl
  have hMatrixυ : MatrixRows "ell.shape" Y υ := by
    intro i
    simpa only [Slice,
      hCopy.frame_arr ("ell.shape" ++ ".s") (by rw [hWrites]; decide),
      hCopy.frame_arr ("ell.shape" ++ ".n") (by rw [hWrites]; decide),
      hCopy.frame_arr ("ell.shape" ++ ".d") (by rw [hWrites]; decide)] using hMatrix i
  obtain ⟨τ, hApply, hOutput, hMatrixτ, _, hCountτ⟩ :=
    (ellipsoidMulVecInitialized_spec B n H Y v hH hY hv hDim hArithmetic)
      υ ⟨hMatrixυ, hNormal,
        by rw [hCopy.frame_arr _ (by rw [hWrites]; decide)]; exact hUS,
        by rw [hCopy.frame_arr _ (by rw [hWrites]; decide)]; exact hUN,
        by rw [hCopy.frame_arr _ (by rw [hWrites]; decide)]; exact hUD,
        hCountυ⟩
  exact ⟨τ, by simpa [applyRecoveryVector] using hCopy.seq hApply,
    hOutput, hMatrixτ, hCountτ⟩

end RecoveryMatrixVectorRAM
end FairDivision.FE.Hardness
