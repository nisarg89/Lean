import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryRowSurplusRAM
import Lax109476Proofs.RamCopy
import Lax109476Proofs.RamCenterUpdate
import Lax109476Proofs.RamZeroArray
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Convert the computed row-mass vector to row surpluses

The imported matrix-vector program leaves the exact row masses in
`ell.u`.  This counted pass computes `max (mass - 1) 0` in each
coordinate and stores a canonical rational surplus vector.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoverySurplusVectorRAM

open RecoveryRowSurplusRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds

/-- Canonical result-register read of one row mass. -/
def readMassRAM : Com :=
  .seq (loadLeft "ell.u") Lax109476Proofs.RamCopy.leftToResult

theorem readMassRAM_spec {n : ℕ}
    (mass : Fin n → ℚ) (i : Fin n) (B H : ℕ)
    (hB : 1 < B) (hnB : n < B) (hHB : H < B)
    (hmass : ∀ j, Height (mass j) H) :
    Spec B
      (fun σ => Represents "ell.u" (List.ofFn mass) σ ∧
        σ.vars "vec.i" = i.val)
      readMassRAM
      (fun _ τ => FractionOutput (mass i) τ) 15 := by
  intro σ hσ
  obtain ⟨υ, hLoad, hLeft⟩ :=
    (loadLeft_spec B "ell.u" (List.ofFn mass) i.val
      (by simp) hB (i.isLt.trans hnB)
      (by simpa using (hmass i).1.trans_lt hHB)
      (by simpa using (hmass i).2.trans_lt hHB)) σ hσ
  obtain ⟨τ, hResult, hFraction⟩ :=
    (Lax109476Proofs.RamCopy.leftToResult_spec B (mass i) hB
      ((hmass i).1.trans_lt hHB) ((hmass i).2.trans_lt hHB))
      υ (by simpa using hLeft)
  exact ⟨τ, by simpa [readMassRAM] using hLoad.seq hResult, hFraction⟩

/-- Actual scalar surplus of a supplied mass coordinate. -/
def surplusValue {n : ℕ} (mass : Fin n → ℚ) (i : Fin n) : ℚ :=
  max (mass i - 1) 0

/-- Exact partial surplus vector and unchanged row masses. -/
def Invariant {n : ℕ} (mass : Fin n → ℚ) (σ : Env) : Prop :=
  Represents "ell.u" (List.ofFn mass) σ ∧
  Represents "fe.column.surplus"
    (Lax109476Proofs.RamCenterUpdate.filled
      (surplusValue mass) (σ.vars "fe.surplus.i")) σ ∧
  σ.vars "fe.surplus.i" ≤ n ∧ σ.vars "fe.n" = n

def surplusStep : Com :=
  .seq (.assign "vec.i" (.var "fe.surplus.i"))
    (.seq readMassRAM
      (.seq rowSurplusFromResultRAM
        (.seq (.assign "vec.i" (.var "fe.surplus.i"))
          (.seq (storeReduced "fe.column.surplus")
            (.assign "fe.surplus.i"
              (.add (.var "fe.surplus.i") (.lit 1)))))))

def surplusLoop : Com :=
  .seq (.assign "fe.surplus.i" (.lit 0))
    (.while (.lt (.var "fe.surplus.i") (.var "fe.n")) surplusStep)

theorem surplusStep_spec {n : ℕ}
    (mass : Fin n → ℚ) (B H : ℕ)
    (hH : 1 ≤ H) (hnB : n < B)
    (hArithmetic : 2 * H ^ 2 + 3 < B)
    (hmass : ∀ j, Height (mass j) H) :
    Spec B
      (fun σ => Invariant mass σ ∧ σ.vars "fe.surplus.i" < n)
      surplusStep
      (fun σ τ => Invariant mass τ ∧
        τ.vars "fe.surplus.i" = σ.vars "fe.surplus.i" + 1)
      (72 * H.size + 160) := by
  have hB : 1 < B := by nlinarith
  have hHB : H < B := by nlinarith
  have hStoreB : 2 * H < B := by nlinarith
  intro σ ⟨⟨hMass, hSurplus, hCursor, hnσ⟩, hLt⟩
  let i : Fin n := ⟨σ.vars "fe.surplus.i", hLt⟩
  have hiB : i.val < B := i.isLt.trans hnB
  let υ := σ.setVar "vec.i" i.val
  have hSetRead : Run B
      (.assign "vec.i" (.var "fe.surplus.i")) σ υ 2 := by
    simpa [υ, Expr.size, i] using
      Run.assign (evalB_var (B := B) (σ := σ)
        (x := "fe.surplus.i") (by simpa [i] using hiB))
  obtain ⟨θ, hRead, hMassResult⟩ :=
    (readMassRAM_spec mass i B H hB hnB hHB hmass)
      υ ⟨by simpa [υ, Represents] using hMass, by simp [υ]⟩
  obtain ⟨ξ, hCompute, hSurplusResult⟩ :=
    (rowSurplusFromResultRAM_spec (mass i) B H hH hArithmetic (hmass i))
      θ hMassResult
  have hReadPrefix := hSetRead.seq (hRead.seq hCompute)
  have hCursorξ : ξ.vars "fe.surplus.i" = i.val :=
    (hReadPrefix.frame_var "fe.surplus.i" (by decide)).trans rfl
  have hSurplusξ : Represents "fe.column.surplus"
      (Lax109476Proofs.RamCenterUpdate.filled (surplusValue mass) i.val) ξ := by
    rcases hSurplus with ⟨hs, hn, hd⟩
    exact ⟨(hReadPrefix.frame_arr _ (by decide)).trans hs,
      (hReadPrefix.frame_arr _ (by decide)).trans hn,
      (hReadPrefix.frame_arr _ (by decide)).trans hd⟩
  let ρ := ξ.setVar "vec.i" i.val
  have hSetWrite : Run B
      (.assign "vec.i" (.var "fe.surplus.i")) ξ ρ 2 := by
    simpa [ρ, Expr.size, hCursorξ] using
      Run.assign (evalB_var (B := B) (σ := ξ)
        (x := "fe.surplus.i") (hCursorξ ▸ hiB))
  have hHeight := rowSurplus_height (mass i) H hH (hmass i)
  obtain ⟨κ, hStore, hStored⟩ :=
    (storeReduced_spec B "fe.column.surplus"
      (Lax109476Proofs.RamCenterUpdate.filled (surplusValue mass) i.val)
      (surplusValue mass i) i.val
      (by simp [Lax109476Proofs.RamCenterUpdate.filled])
      hB hiB (hHeight.1.trans_lt hStoreB) (hHeight.2.trans_lt hStoreB))
      ρ ⟨by simpa [ρ, Represents] using hSurplusξ,
        by simp [ρ], by simpa [ρ, surplusValue, FractionOutput] using hSurplusResult⟩
  have hCursorκ : κ.vars "fe.surplus.i" = i.val :=
    (hStore.frame_var _ (by decide)).trans
      (by simpa [ρ] using hCursorξ)
  have hNextB : i.val + 1 < B := lt_of_le_of_lt i.isLt hnB
  let τ := κ.setVar "fe.surplus.i" (i.val + 1)
  have hInc : Run B
      (.assign "fe.surplus.i" (.add (.var "fe.surplus.i") (.lit 1))) κ τ 4 := by
    simpa [τ, Expr.size, hCursorκ, Bop.apply_add] using
      Run.assign (evalB_bin (op := .add)
        (evalB_var (B := B) (σ := κ)
          (x := "fe.surplus.i") (hCursorκ ▸ hiB))
        (evalB_lit hB) (by simpa only [hCursorκ, Bop.apply_add] using hNextB))
  have hRun : Run B surplusStep σ τ (72 * H.size + 160) := by
    have hCost : 2 + (15 + ((72 * H.size + 124) + (2 + (13 + 4)))) =
        72 * H.size + 160 := by omega
    simpa only [surplusStep, hCost] using
      hSetRead.seq (hRead.seq (hCompute.seq
        (hSetWrite.seq (hStore.seq hInc))))
  have hNext : Represents "fe.column.surplus"
      (Lax109476Proofs.RamCenterUpdate.filled
        (surplusValue mass) (i.val + 1)) κ := by
    rw [← Lax109476Proofs.RamCenterUpdate.filled_step]
    exact hStored
  refine ⟨τ, hRun, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases hMass with ⟨hs, hn, hd⟩
    exact ⟨(hRun.frame_arr _ (by decide)).trans hs,
      (hRun.frame_arr _ (by decide)).trans hn,
      (hRun.frame_arr _ (by decide)).trans hd⟩
  · simpa [τ, Represents] using hNext
  · change i.val + 1 ≤ n
    exact i.isLt
  · exact (hRun.frame_var "fe.n" (by decide)).trans hnσ
  · simp [τ, i]

/-- The counted conversion from actual row masses to the exact surplus vector. -/
theorem surplusLoop_spec {n : ℕ}
    (mass : Fin n → ℚ) (B H : ℕ)
    (hH : 1 ≤ H) (hnB : n < B)
    (hArithmetic : 2 * H ^ 2 + 3 < B)
    (hmass : ∀ j, Height (mass j) H) :
    Spec B
      (fun σ => Represents "ell.u" (List.ofFn mass) σ ∧
        Represents "fe.column.surplus" (List.replicate n 0) σ ∧
        σ.vars "fe.n" = n)
      surplusLoop
      (fun _ τ => Represents "fe.column.surplus"
          (List.ofFn (surplusValue mass)) τ ∧
        Represents "ell.u" (List.ofFn mass) τ ∧
        τ.vars "fe.n" = n)
      ((72 * H.size + 160 + 4) * n + 6) := by
  have hLoop := Spec.forRangeZero "fe.surplus.i" "fe.n"
    (Invariant mass) n (72 * H.size + 160) hnB
    (fun _ h => h.2.2.1) (fun _ h => h.2.2.2)
    (surplusStep_spec mass B H hH hnB hArithmetic hmass)
  refine (hLoop.pre ?_).post ?_
  · intro σ ⟨hMass, hZero, hnσ⟩
    exact ⟨hMass, by simpa [Represents, Lax109476Proofs.RamCenterUpdate.filled_zero] using hZero,
      Nat.zero_le n, hnσ⟩
  · intro σ τ _ ⟨hInv, hCursor⟩
    exact ⟨by simpa [hCursor,
        Lax109476Proofs.RamCenterUpdate.filled_done] using hInv.2.1,
      hInv.1, hInv.2.2.2⟩

end RecoverySurplusVectorRAM
end FairDivision.FE.Hardness
