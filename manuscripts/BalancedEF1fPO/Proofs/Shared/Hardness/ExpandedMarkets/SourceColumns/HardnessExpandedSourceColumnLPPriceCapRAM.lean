import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPExtraRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import Lax109476Proofs.RamMatrixRows
import Lax109476Proofs.RamRationalScalars
import Lax109476Proofs.RamFractionInterface
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Physical row expenditure caps for the column-completion LP

Each row cap is a row-price dot product plus the single retained
expenditure increment.  Both rational arithmetic operations are
borrowed from the existing exact LP certificate library.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRational (FractionOutput)
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RationalArithmeticBounds

/-- Fixed physical arithmetic for the current row's expenditure cap. -/
def rowPriceCapRAM : Com :=
  .seq (.assign "vec.n" (.var "fe.n"))
    (.seq (.assign "row.base"
      (.mul (.var "fe.column.agent") (.var "fe.n")))
      (.seq (rowDotProduct "fe.recovery.Y" "fe.recovery.q")
        (.seq (readLeft "dot")
          (.seq (readRight "fe.column.extra")
            Lax109476Proofs.RamRational.addFraction))))

def rowPriceCapCost (n H : ℕ) : ℕ :=
  6 + ((144 * (cap n H).size + 216 + 4) * n + 12) +
    6 + 6 + (72 * (cap n H).size + 96)

/-- The computed cap is exactly the right-side entry in the structured
column LP.  All arrays and both public loop parameters are preserved. -/
theorem rowPriceCapRAM_spec {n H : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ) (i : Fin n) (B : ℕ)
    (hH : 1 ≤ H)
    (hY : ∀ j g, Height (Y j g) H)
    (hq : ∀ g, Height (q g) H)
    (hExtra : Height (M * selectedDeficit Y q) H)
    (hDim : n * n + n + 1 < B)
    (hArithmetic : 2 * (cap n H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => MatrixRows "fe.recovery.Y" Y σ ∧
        Represents "fe.recovery.q" (List.ofFn q) σ ∧
        Value "fe.column.extra" (M * selectedDeficit Y q) σ ∧
        σ.vars "fe.n" = n ∧
        σ.vars "fe.column.agent" = i.val)
      rowPriceCapRAM
      (fun σ τ => FractionOutput (rowPriceCap Y q M i) τ ∧
        τ.arrs = σ.arrs ∧
        Value "fe.column.extra" (M * selectedDeficit Y q) τ ∧
        τ.vars "fe.n" = n ∧
        τ.vars "fe.column.agent" = i.val)
      (rowPriceCapCost n H) := by
  have hB : 1 < B := by nlinarith
  have hCapB : cap n H < B := by nlinarith
  have hBaseB : i.val * n + n < B := by
    have := i.isLt
    nlinarith
  have hExtraCap : Height (M * selectedDeficit Y q) (cap n H) :=
    height_mono _ hExtra (cap_ge n H hH).2
  have hPriceIdentity :
      prefixValue (List.ofFn (Y i)) (List.ofFn q) n =
        ∑ g : Fin n, q g * Y i g := by
    rw [prefix_ofFn]
    apply Finset.sum_congr rfl
    intro g _
    ring
  have hPriceHeight : Height (∑ g : Fin n, q g * Y i g) (cap n H) := by
    rw [← hPriceIdentity]
    exact prefix_height (List.ofFn (Y i)) (List.ofFn q)
      n H n hH (by simp) (by simp) le_rfl
      (by intro r hr; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hr; exact hY i g)
      (by intro r hr; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hr; exact hq g)
  intro σ ⟨hMatrix, hPrices, hExtraσ, hnσ, hAgentσ⟩
  let υ := σ.setVar "vec.n" n
  have hSetN : Run B (.assign "vec.n" (.var "fe.n")) σ υ 2 := by
    simpa [υ, Expr.size, hnσ] using
      Run.assign (evalB_var (B := B) (σ := σ)
        (x := "fe.n") (by rw [hnσ]; omega))
  let θ := υ.setVar "row.base" (i.val * n)
  have hSetBase : Run B
      (.assign "row.base"
        (.mul (.var "fe.column.agent") (.var "fe.n"))) υ θ 4 := by
    have hnυ : υ.vars "fe.n" = n := by simpa [υ] using hnσ
    have hAgentυ : υ.vars "fe.column.agent" = i.val := by
      simpa [υ] using hAgentσ
    simpa [θ, Expr.size, hnυ, hAgentυ, Bop.apply_mul] using
      Run.assign (evalB_bin (op := .mul)
        (evalB_var (B := B) (σ := υ)
          (x := "fe.column.agent") (by rw [hAgentυ]; omega))
        (evalB_var (B := B) (σ := υ)
          (x := "fe.n") (by rw [hnυ]; omega))
        (by rw [hAgentυ,hnυ]; change i.val * n < B; omega))
  obtain ⟨ξ, hDot, hDotValue, _⟩ :=
    (rowDotProduct_frame_spec B (i.val * n) n H
      "fe.recovery.Y" "fe.recovery.q"
      (List.ofFn (Y i)) (List.ofFn q)
      (by simp) (by simp) hH
      (by intro r hr; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hr; exact hY i g)
      (by intro r hr; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hr; exact hq g)
      hBaseB hArithmetic)
      θ ⟨by simpa [θ, υ, Slice] using hMatrix i,
        by simpa [θ, υ, Represents] using hPrices,
        by simp [θ], by simp [θ, υ]⟩
  have hDotScalar : Value "dot" (∑ g : Fin n, q g * Y i g) ξ := by
    simpa [Value, DotOutput, hPriceIdentity] using hDotValue
  obtain ⟨ρ, hReadDot, hLeft⟩ :=
    (readLeft_spec B "dot" (∑ g : Fin n, q g * Y i g)
      hB (hPriceHeight.1.trans_lt hCapB)
      (hPriceHeight.2.trans_lt hCapB)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) ξ hDotScalar
  have hPrefix := hSetN.seq (hSetBase.seq (hDot.seq hReadDot))
  have hExtraρ : Value "fe.column.extra" (M * selectedDeficit Y q) ρ := by
    simpa only [Value,
      hPrefix.frame_var ("fe.column.extra" ++ ".s") (by decide),
      hPrefix.frame_var ("fe.column.extra" ++ ".n") (by decide),
      hPrefix.frame_var ("fe.column.extra" ++ ".d") (by decide)] using hExtraσ
  obtain ⟨κ, hReadExtra, hRight⟩ :=
    (readRight_spec B "fe.column.extra" (M * selectedDeficit Y q)
      hB (hExtraCap.1.trans_lt hCapB)
      (hExtraCap.2.trans_lt hCapB)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) ρ hExtraρ
  have hLeftκ : LeftValue (∑ g : Fin n, q g * Y i g) κ := by
    simpa only [LeftValue,
      hReadExtra.frame_var "left.s" (by decide),
      hReadExtra.frame_var "left.n" (by decide),
      hReadExtra.frame_var "left.d" (by decide)] using hLeft
  obtain ⟨τ, hAdd, hCap⟩ :=
    (add_spec B (cap n H) (∑ g : Fin n, q g * Y i g)
      (M * selectedDeficit Y q) hArithmetic
      hPriceHeight hExtraCap) κ ⟨hLeftκ, hRight⟩
  have hRun : Run B rowPriceCapRAM σ τ (rowPriceCapCost n H) := by
    have cost :
        2 + (4 + ((144 * (cap n H).size + 216 + 4) * n + 12 +
          (6 + (6 + (72 * (cap n H).size + 96))))) = rowPriceCapCost n H := by
      unfold rowPriceCapCost
      omega
    simpa only [rowPriceCapRAM,cost] using
      hSetN.seq (hSetBase.seq
        (hDot.seq (hReadDot.seq (hReadExtra.seq hAdd))))
  refine ⟨τ, hRun, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [rowPriceCap] using hCap
  · funext a
    have noWrites : rowPriceCapRAM.warrs = [] := by decide
    exact hRun.frame_arr a (by simp [noWrites])
  · simpa only [Value,
      hRun.frame_var ("fe.column.extra" ++ ".s") (by decide),
      hRun.frame_var ("fe.column.extra" ++ ".n") (by decide),
      hRun.frame_var ("fe.column.extra" ++ ".d") (by decide)] using hExtraσ
  · exact (hRun.frame_var "fe.n" (by decide)).trans hnσ
  · exact (hRun.frame_var "fe.column.agent" (by decide)).trans hAgentσ

end SourceColumnLP
end FairDivision.FE.Hardness
