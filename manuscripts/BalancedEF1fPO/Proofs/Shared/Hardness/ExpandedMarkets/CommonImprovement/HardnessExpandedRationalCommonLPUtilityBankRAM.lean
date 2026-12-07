import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPUtilityRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalBankSegmentCopyRAM
import Lax109476Proofs.RamCenterUpdate
import Mathlib.Tactic

/-!
# Counted incumbent-utility tail of the common-gain LP bank

The valuation prefix is already present.  For each buyer, this fixed
loop computes the actual row dot product and stores its canonical
rational result in the next bank cell.  Its invariant retains the two
source matrices and the reusable row workspace.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RationalArithmeticBounds

/-- Exact utility-tail contents after the first `k` buyers. -/
def utilityBankFilled {A : ℕ}
    (w x : Fin A → Fin A → ℚ) (k : ℕ) : List ℚ :=
  RationalBankSegmentCopy.filled (RationalMatrixRows.flat w)
    (ownUtility w x) 0 k

theorem utilityBankFilled_zero {A : ℕ}
    (w x : Fin A → Fin A → ℚ) :
    utilityBankFilled w x 0 =
      RationalMatrixRows.flat w ++ List.replicate A 0 := by
  simp [utilityBankFilled, RationalBankSegmentCopy.filled_zero]

theorem utilityBankFilled_done {A : ℕ}
    (w x : Fin A → Fin A → ℚ) :
    utilityBankFilled w x A = sourceBank w x := by
  simp [utilityBankFilled, RationalBankSegmentCopy.filled_done,
    sourceBank, RationalMatrixRows.flat]

theorem utilityBankFilled_length {A : ℕ}
    (w x : Fin A → Fin A → ℚ) (k : ℕ) :
    (utilityBankFilled w x k).length = A * A + A := by
  simp [utilityBankFilled, RationalBankSegmentCopy.filled_length,
    RationalMatrixRows.flat_length]

theorem utilityBankFilled_step {A : ℕ}
    (w x : Fin A → Fin A → ℚ) (i : Fin A) :
    (utilityBankFilled w x i.val).set
        (A * A + i.val) (ownUtility w x i) =
      utilityBankFilled w x (i.val + 1) := by
  simpa [utilityBankFilled, RationalMatrixRows.flat_length] using
    RationalBankSegmentCopy.filled_step
      (RationalMatrixRows.flat w) (ownUtility w x) 0 i

/-- Numeric source context and exact bank prefix at the current buyer. -/
def UtilityBankInvariant {A : ℕ}
    (w x : Fin A → Fin A → ℚ) (σ : Env) : Prop :=
  MatrixRows "fe.recovery.w" w σ ∧
  MatrixRows "fe.recovery.x" x σ ∧
  Represents "fe.pareto.bank"
    (utilityBankFilled w x (σ.vars "fe.common.agent")) σ ∧
  (σ.arrs "fe.common.xrow.s").length = A ∧
  (σ.arrs "fe.common.xrow.n").length = A ∧
  (σ.arrs "fe.common.xrow.d").length = A ∧
  σ.vars "fe.common.agent" ≤ A ∧
  σ.vars "fe.a" = A ∧
  σ.vars "fe.a2" = A * A

/-- Calculate one utility, store it at the current tail index, advance. -/
def utilityBankStep : Com :=
  .seq buyerUtilityRAM
    (.seq (.assign "vec.i"
      (.add (.var "fe.a2") (.var "fe.common.agent")))
      (.seq (storeReduced "fe.pareto.bank")
        (.assign "fe.common.agent"
          (.add (.var "fe.common.agent") (.lit 1)))))

def utilityBankLoop : Com :=
  .seq (.assign "fe.common.agent" (.lit 0))
    (.while (.lt (.var "fe.common.agent") (.var "fe.a"))
      utilityBankStep)

/-- Cost of one actual incumbent-utility computation. -/
def buyerUtilityCost (A H : ℕ) : ℕ :=
  6 + (77 * A + 24) +
    ((144 * (cap A H).size + 216 + 4) * A + 12) + 6

theorem utilityBankStep_spec {A H : ℕ}
    (w x : Fin A → Fin A → ℚ) (B : ℕ)
    (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hx : ∀ i g, Height (x i g) H)
    (hDim : A * A + A + 1 < B)
    (hArithmetic : 2 * (cap A H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => UtilityBankInvariant w x σ ∧
        σ.vars "fe.common.agent" < A)
      utilityBankStep
      (fun σ τ => UtilityBankInvariant w x τ ∧
        τ.vars "fe.common.agent" =
          σ.vars "fe.common.agent" + 1)
      (buyerUtilityCost A H + 21) := by
  have hB : 1 < B := by nlinarith
  have hCapB : cap A H < B := by nlinarith
  intro σ ⟨⟨hW, hX, hBank, hS, hN, hD,
    hCursor, hA, hA2⟩, hLt⟩
  let i : Fin A := ⟨σ.vars "fe.common.agent", hLt⟩
  obtain ⟨υ, hCalc, hFraction, _, _, hScratch,
    hAυ, hCursorυ⟩ :=
    (buyerUtilityRAM_spec w x i B hH hw hx hDim hArithmetic)
      σ ⟨hW, hX, hS, hN, hD, hA, rfl⟩
  have hA2υ : υ.vars "fe.a2" = A * A :=
    (hCalc.frame_var "fe.a2" (by decide)).trans hA2
  have hBankυ : Represents "fe.pareto.bank"
      (utilityBankFilled w x i.val) υ := by
    rcases hBank with ⟨hs, hn, hd⟩
    exact ⟨(hCalc.frame_arr _ (by decide)).trans hs,
      (hCalc.frame_arr _ (by decide)).trans hn,
      (hCalc.frame_arr _ (by decide)).trans hd⟩
  have hIndexB : A * A + i.val < B := by have := i.isLt; omega
  let θ := υ.setVar "vec.i" (A * A + i.val)
  have hSetIndex : Run B
      (.assign "vec.i"
        (.add (.var "fe.a2") (.var "fe.common.agent")))
      υ θ 4 := by
    have hA2Eval : (Expr.var "fe.a2").evalB B υ = some (A * A) :=
      evalB_var_iff.mpr ⟨hA2υ.symm, by rw [hA2υ]; omega⟩
    have hAgentEval : (Expr.var "fe.common.agent").evalB B υ = some i.val :=
      evalB_var_iff.mpr ⟨hCursorυ.symm, by rw [hCursorυ]; omega⟩
    have hEval : (Expr.add (.var "fe.a2") (.var "fe.common.agent")).evalB B υ =
        some (A * A + i.val) := by
      simpa only [Expr.add_def, Bop.apply_add] using
        (evalB_bin (op := .add) hA2Eval hAgentEval
          (by simpa only [Bop.apply_add] using hIndexB))
    simpa only [θ, Expr.size, Expr.add_def] using Run.assign hEval
  have hIndex : A * A + i.val <
      (utilityBankFilled w x i.val).length := by
    rw [utilityBankFilled_length]
    have := i.isLt
    omega
  have hUtilityHeight := ownUtility_dotHeight w x hH hw hx i
  obtain ⟨ξ, hStore, hStored⟩ :=
    (storeReduced_spec B "fe.pareto.bank"
      (utilityBankFilled w x i.val) (ownUtility w x i)
      (A * A + i.val) hIndex hB hIndexB
      (hUtilityHeight.1.trans_lt hCapB)
      (hUtilityHeight.2.trans_lt hCapB))
      θ ⟨by simpa [θ, Represents] using hBankυ,
        by simp [θ], by
          simpa [θ, Lax109476Proofs.RamRational.FractionOutput, Env.setVar] using hFraction⟩
  have hCursorξ : ξ.vars "fe.common.agent" = i.val :=
    (hStore.frame_var _ (by decide)).trans
      (by simpa [θ] using hCursorυ)
  have hiB : i.val < B := by have := i.isLt; omega
  have hNextB : i.val + 1 < B := by have := i.isLt; omega
  let τ := ξ.setVar "fe.common.agent" (i.val + 1)
  have hInc : Run B
      (.assign "fe.common.agent"
        (.add (.var "fe.common.agent") (.lit 1)))
      ξ τ 4 := by
    have hAgentEval : (Expr.var "fe.common.agent").evalB B ξ = some i.val :=
      evalB_var_iff.mpr ⟨hCursorξ.symm, by rw [hCursorξ]; exact hiB⟩
    have hEval : (Expr.add (.var "fe.common.agent") (.lit 1)).evalB B ξ =
        some (i.val + 1) := by
      simpa only [Expr.add_def, Bop.apply_add] using
        (evalB_bin (op := .add) hAgentEval (evalB_lit hB)
          (by simpa only [Bop.apply_add] using hNextB))
    simpa only [τ, Expr.size, Expr.add_def] using Run.assign hEval
  have hRun : Run B utilityBankStep σ τ
      (buyerUtilityCost A H + 21) := by
    simpa [utilityBankStep, buyerUtilityCost, Nat.add_assoc] using
      hCalc.seq (hSetIndex.seq (hStore.seq hInc))
  have hTail := hSetIndex.seq (hStore.seq hInc)
  have hScratchτ : Represents "fe.common.xrow"
      (List.ofFn (x i)) τ := by
    rcases hScratch with ⟨hs, hn, hd⟩
    exact ⟨(hTail.frame_arr _ (by decide)).trans hs,
      (hTail.frame_arr _ (by decide)).trans hn,
      (hTail.frame_arr _ (by decide)).trans hd⟩
  have hNext : Represents "fe.pareto.bank"
      (utilityBankFilled w x (i.val + 1)) ξ := by
    rw [← utilityBankFilled_step w x i]
    exact hStored
  refine ⟨τ, hRun, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    simpa only [Slice,
      hRun.frame_arr ("fe.recovery.w" ++ ".s") (by decide),
      hRun.frame_arr ("fe.recovery.w" ++ ".n") (by decide),
      hRun.frame_arr ("fe.recovery.w" ++ ".d") (by decide)] using hW j
  · intro j
    simpa only [Slice,
      hRun.frame_arr ("fe.recovery.x" ++ ".s") (by decide),
      hRun.frame_arr ("fe.recovery.x" ++ ".n") (by decide),
      hRun.frame_arr ("fe.recovery.x" ++ ".d") (by decide)] using hX j
  · simpa [τ, Represents] using hNext
  · change (τ.arrs ("fe.common.xrow" ++ ".s")).length = A
    rw [hScratchτ.1, List.length_map, List.length_ofFn]
  · change (τ.arrs ("fe.common.xrow" ++ ".n")).length = A
    rw [hScratchτ.2.1, List.length_map, List.length_ofFn]
  · change (τ.arrs ("fe.common.xrow" ++ ".d")).length = A
    rw [hScratchτ.2.2, List.length_map, List.length_ofFn]
  · change i.val + 1 ≤ A
    exact i.isLt
  · exact (hRun.frame_var "fe.a" (by decide)).trans hA
  · exact (hRun.frame_var "fe.a2" (by decide)).trans hA2
  · simp [τ, i]

/-- Fill the entire utility tail using a single fixed buyer loop. -/
theorem utilityBankLoop_spec {A H : ℕ}
    (w x : Fin A → Fin A → ℚ) (B : ℕ)
    (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hx : ∀ i g, Height (x i g) H)
    (hDim : A * A + A + 1 < B)
    (hArithmetic : 2 * (cap A H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => MatrixRows "fe.recovery.w" w σ ∧
        MatrixRows "fe.recovery.x" x σ ∧
        Represents "fe.pareto.bank"
          (RationalMatrixRows.flat w ++ List.replicate A 0) σ ∧
        (σ.arrs "fe.common.xrow.s").length = A ∧
        (σ.arrs "fe.common.xrow.n").length = A ∧
        (σ.arrs "fe.common.xrow.d").length = A ∧
        σ.vars "fe.a" = A ∧ σ.vars "fe.a2" = A * A)
      utilityBankLoop
      (fun _ τ => Represents "fe.pareto.bank" (sourceBank w x) τ ∧
        MatrixRows "fe.recovery.w" w τ ∧
        MatrixRows "fe.recovery.x" x τ ∧
        τ.vars "fe.a" = A ∧ τ.vars "fe.a2" = A * A)
      ((buyerUtilityCost A H + 21 + 4) * A + 6) := by
  have hLoop := Spec.forRangeZero
    "fe.common.agent" "fe.a" (UtilityBankInvariant w x)
    A (buyerUtilityCost A H + 21) (by omega : A < B)
    (by intro σ h; rcases h with ⟨_, _, _, _, _, _, hCursor, _, _⟩; exact hCursor)
    (by intro σ h; rcases h with ⟨_, _, _, _, _, _, _, hA, _⟩; exact hA)
    (utilityBankStep_spec w x B hH hw hx hDim hArithmetic)
  refine (hLoop.pre ?_).post ?_
  · intro σ ⟨hW, hX, hBank, hS, hN, hD, hA, hA2⟩
    simp_all [UtilityBankInvariant, utilityBankFilled_zero,
      MatrixRows, Slice, Represents]
  · intro σ τ _ ⟨hInv, hCursor⟩
    rcases hInv with ⟨hW, hX, hBank, _, _, _, _, hA, hA2⟩
    exact ⟨by simpa [hCursor, utilityBankFilled_done] using hBank,
      hW, hX, hA, hA2⟩

end RationalCommonLP
end FairDivision.FE.Hardness
