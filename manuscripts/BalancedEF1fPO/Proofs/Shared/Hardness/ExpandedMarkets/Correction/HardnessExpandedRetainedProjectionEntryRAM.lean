import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedProjectionEntryRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryAllowedTableRAM
import Lax109476Proofs.RamPadSelector
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# Retain exactly the manuscript's allowed projected mass

The previously computed allowed-edge bit is the paper's test that a
source price is zero or the buyer approves the source good. Its zero
branch emits zero without calculating a block sum. Its one branch
executes the actual projection program.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RetainedProjectionEntryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds

/-- Read a previously calculated source-support bit and select the entry. -/
def program : Com :=
  .seq (.assign "projection.allowed.index"
    (.add (.mul (.var "fe.source.agent") (.var "fe.n")) (.var "fe.source.good")))
    (.seq (.assign "projection.allowed.bit"
      (.get "fe.allowed" (.var "projection.allowed.index")))
      (.ite (.eq (.var "projection.allowed.bit") (.lit 1))
        ProjectionEntryRAM.program (Lax109476Proofs.RamPadSelector.constantFraction 0)))

def programCost (k T H : ℕ) : ℕ := ProjectionEntryRAM.programCost k T H + 20

/-- Apply the exact allowed-edge test used by the mathematical retained
matrix. The source table itself was produced from utilities and prices. -/
theorem program_spec {n k T d H : ℕ}
    (hk : 0 < k)
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) (B : ℕ) (hH : 1 ≤ H)
    (hx : ∀ a j, Height (x a j) H)
    (hDim : ProjectionTermIndexRAM.DimensionBound n k T B)
    (hSourceDim : n * n + n + 1 < B)
    (hCount : ProjectionTermOrder.count k T < B)
    (hSumWidth : 2 * (ProjectionSumRAM.operandHeight k T H) ^ 2 + 3 < B)
    (hProductWidth : 2 * (ProjectionEntryRAM.operandHeight k T H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Represents "fe.recovery.x" (RationalMatrixRows.flat x) σ ∧
        ProjectionTermIndexRAM.Context (k := k) (T := T) i g σ ∧
        σ.vars "projection.count" = ProjectionTermOrder.count k T ∧
        Value "projection.inverse" (k : ℚ)⁻¹ σ ∧
        σ.arrs "fe.allowed" = SupportCorrectionLP.allowedWordArray (sourceAllowedBool u q))
      program
      (fun σ τ => Lax109476Proofs.RamRational.FractionOutput
          (expandedRetainedSourceMassRat (d := d) u q x i g) τ ∧
        τ.arrs = σ.arrs ∧ ProjectionTermIndexRAM.Context (k := k) (T := T) i g τ ∧
        Value "projection.inverse" (k : ℚ)⁻¹ τ)
      (programCost k T H) := by
  have hB : 1 < B := by nlinarith
  have hIndex : i.val * n + g.val < n * n := RationalMatrixRows.row_index_lt i g
  have hMeaning := sourceAllowedBool_iff u q i g
  have hProjection := ProjectionEntryRAM.program_spec (d := d)
    hk x i g B hH hx hDim hCount hSumWidth hProductWidth
  intro σ ⟨hX, hContext, hCountσ, hInverseσ, hTable⟩
  have hn : σ.vars "fe.n" = n := hContext.2.1
  have hi : σ.vars "fe.source.agent" = i.val := hContext.2.2.2.2.2.2.1
  have hg : σ.vars "fe.source.good" = g.val := hContext.2.2.2.2.2.2.2
  have hAgent : (Expr.var "fe.source.agent").evalB B σ = some i.val := by
    simpa only [hi] using (evalB_var (B := B) (σ := σ) (x := "fe.source.agent")
      (by rw [hi]; have := i.isLt; omega))
  have hGood : (Expr.var "fe.source.good").evalB B σ = some g.val := by
    simpa only [hg] using (evalB_var (B := B) (σ := σ) (x := "fe.source.good")
      (by rw [hg]; have := g.isLt; omega))
  have hN : (Expr.var "fe.n").evalB B σ = some n := by
    simpa only [hn] using (evalB_var (B := B) (σ := σ) (x := "fe.n") (by rw [hn]; omega))
  let index := i.val * n + g.val
  have hIndexB : index < B := by dsimp [index]; omega
  let υ := σ.setVar "projection.allowed.index" index
  have hSetIndex : Run B (.assign "projection.allowed.index"
      (.add (.mul (.var "fe.source.agent") (.var "fe.n")) (.var "fe.source.good"))) σ υ 6 := by
    have hProduct : i.val * n < B := by omega
    exact Run.assign (evalB_bin (op := .add) (evalB_bin (op := .mul) hAgent hN hProduct) hGood hIndexB)
  have hIndexEval : (Expr.var "projection.allowed.index").evalB B υ = some index := by
    simpa [υ] using (evalB_var (B := B) (σ := υ) (x := "projection.allowed.index")
      (by simpa [υ] using hIndexB))
  let selected := if sourceAllowedBool u q i g then 1 else 0
  have hRead : (υ.arrs "fe.allowed")[index]? = some selected := by
    simpa [υ, hTable, index, selected] using
      SupportCorrectionLP.allowedWordArray_get (sourceAllowedBool u q) i g
  have hSelectedB : selected < B := by dsimp [selected]; split <;> omega
  let θ := υ.setVar "projection.allowed.bit" selected
  have hLoad : Run B (.assign "projection.allowed.bit"
      (.get "fe.allowed" (.var "projection.allowed.index"))) υ θ 3 :=
    Run.assign (evalB_get hIndexEval hRead hSelectedB)
  have hSetBit : (Expr.var "projection.allowed.bit").evalB B θ = some selected := by
    simpa [θ] using (evalB_var (B := B) (σ := θ) (x := "projection.allowed.bit")
      (by simpa [θ] using hSelectedB))
  have hCondition := evalB_condEq hSetBit (evalB_lit (B := B) (σ := θ) hB)
  have hContextθ : ProjectionTermIndexRAM.Context (k := k) (T := T) i g θ := by
    simpa [ProjectionTermIndexRAM.Context, θ, υ] using hContext
  have hInverseθ : Value "projection.inverse" (k : ℚ)⁻¹ θ := by
    simpa [Value, String.reduceAppend, θ, υ] using hInverseσ
  by_cases hAllow : sourceAllowedBool u q i g = true
  · have hTest : (Cond.eq (.var "projection.allowed.bit") (.lit 1)).evalB B θ = some true := by
      simpa [selected, hAllow] using hCondition
    obtain ⟨τ, hRun, hResult, hArrs, hCtx, hInv⟩ :=
      hProjection θ ⟨hX, hContextθ, by simpa [θ, υ] using hCountσ, hInverseθ⟩
    refine ⟨τ, ?_, ?_, hArrs, hCtx, hInv⟩
    · exact (hSetIndex.seq (hLoad.seq (Run.ite_true hTest hRun))).mono (by simp [programCost] <;> omega)
    · simpa only [expandedRetainedSourceMassRat, if_pos (hMeaning.mp hAllow)] using hResult
  · have hTest : (Cond.eq (.var "projection.allowed.bit") (.lit 1)).evalB B θ = some false := by
      simpa [selected, hAllow] using hCondition
    obtain ⟨τ, hRun, hResult⟩ :=
      Lax109476Proofs.RamPadSelector.constantFraction_spec B 0 hB (by omega) θ trivial
    have hCtx : ProjectionTermIndexRAM.Context (k := k) (T := T) i g τ := by
      simpa only [ProjectionTermIndexRAM.Context,
        hRun.frame_var "fe.a" (by decide), hRun.frame_var "fe.n" (by decide),
        hRun.frame_var "fe.k" (by decide), hRun.frame_var "projection.rows" (by decide),
        hRun.frame_var "projection.interp" (by decide), hRun.frame_var "projection.original.end" (by decide),
        hRun.frame_var "fe.source.agent" (by decide), hRun.frame_var "fe.source.good" (by decide)]
        using hContextθ
    have hInv := Lax109476Proofs.RamScalarFrame.value_frame hRun _ _ hInverseθ
      (by decide) (by decide) (by decide)
    refine ⟨τ, ?_, ?_, hRun.frame_arrs_eqOn (by rfl), hCtx, hInv⟩
    · exact (hSetIndex.seq (hLoad.seq (Run.ite_false hTest hRun))).mono (by simp [programCost] <;> omega)
    · simpa only [expandedRetainedSourceMassRat, if_neg (fun h => hAllow (hMeaning.mpr h)),
        Nat.cast_zero] using hResult

end RetainedProjectionEntryRAM
end FairDivision.FE.Hardness
