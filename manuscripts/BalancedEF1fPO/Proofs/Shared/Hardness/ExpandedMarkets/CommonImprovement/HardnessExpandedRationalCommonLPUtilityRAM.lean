import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPDescriptor
import Lax109476Proofs.RamRowCopy
import Lax109476Proofs.RamMatrixRows
import Lax808846Proofs.Frame
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Physical incumbent-utility calculation for the common-gain LP

One allocation row is copied to a reusable rational scratch vector.
The existing row-dot-product command reads the corresponding valuation
row and computes the buyer's incumbent utility.  No optimization or
choice is hidden in this source-bank preparation.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RationalArithmeticBounds

/-- Copy the canonical dot-product result into the generic rational
result registers. -/
def utilityDotToResult : Com :=
  .seq (.assign "rat.s" (.var "dot.s"))
    (.seq (.assign "rat.n" (.var "dot.n"))
      (.assign "rat.d" (.var "dot.d")))

theorem utilityDotToResult_spec
    (q : ℚ) (B H : ℕ) (hB : 1 < B)
    (hHB : H < B) (hq : Height q H) :
    Spec B (DotOutput q) utilityDotToResult
      (fun _ τ => FractionOutput q τ) 6 := by
  intro σ hσ
  have hs : σ.vars "dot.s" < B := hσ.2.2.2.trans_lt hB
  have hn : σ.vars "dot.n" < B := by
    rw [hσ.2.1]
    exact hq.1.trans_lt hHB
  have hd : σ.vars "dot.d" < B := by
    rw [hσ.2.2.1]
    exact hq.2.trans_lt hHB
  have hvalue : fractionValue (σ.vars "dot.s") q.num.natAbs q.den = q := by
    simpa only [hσ.2.1, hσ.2.2.1] using hσ.1
  run_vcg
  all_goals simp_all [utilityDotToResult, DotOutput, FractionOutput]

/-- The dot-product library's height controls every incumbent utility. -/
theorem ownUtility_dotHeight {A H : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hx : ∀ i g, Height (x i g) H)
    (i : Fin A) :
    Height (ownUtility w x i) (cap A H) := by
  have h := prefix_height
    (List.ofFn (w i)) (List.ofFn (x i)) A H A
    hH (by simp) (by simp) le_rfl
    (by intro q hq; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hq; exact hw i g)
    (by intro q hq; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hq; exact hx i g)
  simpa [prefix_ofFn, ownUtility] using h

/-- A fixed program calculates the utility of the buyer whose numeric
index is in `fe.common.agent`. -/
def buyerUtilityRAM : Com :=
  .seq (.assign "vec.n" (.var "fe.a"))
    (.seq (.assign "row.base"
      (.mul (.var "fe.common.agent") (.var "fe.a")))
      (.seq (Lax109476Proofs.RamRowCopy.copyRow
        "fe.recovery.x" "fe.common.xrow")
        (.seq (rowDotProduct "fe.recovery.w" "fe.common.xrow")
          utilityDotToResult)))

/-- Both original matrices remain available for all later buyers. -/
theorem buyerUtilityRAM_spec {A H : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (i : Fin A) (B : ℕ)
    (hH : 1 ≤ H)
    (hw : ∀ j g, Height (w j g) H)
    (hx : ∀ j g, Height (x j g) H)
    (hDim : A * A + A + 1 < B)
    (hArithmetic : 2 * (cap A H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => MatrixRows "fe.recovery.w" w σ ∧
        MatrixRows "fe.recovery.x" x σ ∧
        (σ.arrs "fe.common.xrow.s").length = A ∧
        (σ.arrs "fe.common.xrow.n").length = A ∧
        (σ.arrs "fe.common.xrow.d").length = A ∧
        σ.vars "fe.a" = A ∧
        σ.vars "fe.common.agent" = i.val)
      buyerUtilityRAM
      (fun _ τ => FractionOutput (ownUtility w x i) τ ∧
        MatrixRows "fe.recovery.w" w τ ∧
        MatrixRows "fe.recovery.x" x τ ∧
        Represents "fe.common.xrow" (List.ofFn (x i)) τ ∧
        τ.vars "fe.a" = A ∧
        τ.vars "fe.common.agent" = i.val)
      (6 + (77 * A + 24) +
        ((144 * (cap A H).size + 216 + 4) * A + 12) + 6) := by
  have hB : 1 < B := by nlinarith
  have hCap : cap A H < B := by nlinarith
  have hHcap := (cap_ge A H hH).2
  have hHB : H < B := hHcap.trans_lt hCap
  have hBase : i.val * A + A < B := by
    have := i.isLt
    nlinarith
  have hDisjoint : Lax109476Proofs.RamCopy.Disjoint
      "fe.recovery.x" "fe.common.xrow" := by
    intro s hs t ht
    simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
    rcases hs with rfl | rfl | rfl <;>
      rcases ht with rfl | rfl | rfl <;> decide
  intro σ ⟨hW, hX, hS, hN, hD, hA, hAgent⟩
  let υ := σ.setVar "vec.n" A
  have hSetN : Run B (.assign "vec.n" (.var "fe.a")) σ υ 2 := by
    simpa [υ, Expr.size, hA] using
      Run.assign (evalB_var (B := B) (σ := σ)
        (x := "fe.a") (by rw [hA]; omega))
  let θ := υ.setVar "row.base" (i.val * A)
  have hSetBase : Run B
      (.assign "row.base"
        (.mul (.var "fe.common.agent") (.var "fe.a"))) υ θ 4 := by
    have hAυ : υ.vars "fe.a" = A := by simpa [υ] using hA
    have hAgentυ : υ.vars "fe.common.agent" = i.val := by
      simpa [υ] using hAgent
    simpa [θ, Expr.size, hAυ, hAgentυ, Bop.apply_mul] using
      Run.assign (evalB_bin (op := .mul)
        (evalB_var (B := B) (σ := υ)
          (x := "fe.common.agent") (by rw [hAgentυ]; omega))
        (evalB_var (B := B) (σ := υ)
          (x := "fe.a") (by rw [hAυ]; omega))
        (by simpa only [Bop.apply_mul, hAgentυ, hAυ] using
          (show i.val * A < B by omega)))
  obtain ⟨ξ, hCopy, hXRow, _, hVecN, hRowBase⟩ :=
    (Lax109476Proofs.RamRowCopy.copyRow_spec
      B A H (i.val * A)
      "fe.recovery.x" "fe.common.xrow" (x i)
      hB hBase hHB (hx i) hDisjoint)
      θ ⟨by simpa [θ, υ, Slice] using hX i,
        by simpa [θ, υ] using hS,
        by simpa [θ, υ] using hN,
        by simpa [θ, υ] using hD,
        by simp [θ, υ], by simp [θ]⟩
  have hWξ : Slice "fe.recovery.w" (List.ofFn (w i))
      (i.val * A) ξ := by
    have hWθ : Slice "fe.recovery.w" (List.ofFn (w i))
        (i.val * A) θ := by
      simpa [θ, υ, Slice] using hW i
    simpa only [Slice,
      hCopy.frame_arr ("fe.recovery.w" ++ ".s") (by decide),
      hCopy.frame_arr ("fe.recovery.w" ++ ".n") (by decide),
      hCopy.frame_arr ("fe.recovery.w" ++ ".d") (by decide)] using hWθ
  obtain ⟨ρ, hDot, hUtility, _, hXRowρ, _, _, _⟩ :=
    (rowDotProduct_spec B (i.val * A) A H
      "fe.recovery.w" "fe.common.xrow"
      (List.ofFn (w i)) (List.ofFn (x i))
      (by simp) (by simp) hH
      (by intro q hq; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hq; exact hw i g)
      (by intro q hq; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hq; exact hx i g)
      hBase hArithmetic)
      ξ ⟨hWξ, hXRow, hRowBase, hVecN⟩
  have hUtilityρ : DotOutput (ownUtility w x i) ρ := by
    simpa [prefix_ofFn, ownUtility] using hUtility
  obtain ⟨τ, hResult, hFraction⟩ :=
    (utilityDotToResult_spec (ownUtility w x i) B (cap A H)
      hB hCap (ownUtility_dotHeight w x hH hw hx i))
      ρ hUtilityρ
  have hRun : Run B buyerUtilityRAM σ τ
      (6 + (77 * A + 24) +
        ((144 * (cap A H).size + 216 + 4) * A + 12) + 6) := by
    unfold buyerUtilityRAM
    convert hSetN.seq (hSetBase.seq (hCopy.seq (hDot.seq hResult))) using 1 <;> ring
  refine ⟨τ, hRun, hFraction, ?_, ?_, ?_, ?_, ?_⟩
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
  · simpa only [Represents,
      hResult.frame_arr ("fe.common.xrow" ++ ".s") (by decide),
      hResult.frame_arr ("fe.common.xrow" ++ ".n") (by decide),
      hResult.frame_arr ("fe.common.xrow" ++ ".d") (by decide)] using hXRowρ
  · exact (hRun.frame_var "fe.a" (by decide)).trans hA
  · exact (hRun.frame_var "fe.common.agent" (by decide)).trans hAgent

end RationalCommonLP
end FairDivision.FE.Hardness
