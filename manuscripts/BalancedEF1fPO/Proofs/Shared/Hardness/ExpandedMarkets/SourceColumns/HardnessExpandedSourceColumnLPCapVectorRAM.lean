import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPPriceCapRAM
import Lax109476Proofs.RamCenterUpdate
import Mathlib.Tactic

/-!
# Compute every column-LP expenditure cap

The fixed row-cap command is executed once per source agent.  A single
rational vector stores the canonical results and can then be copied to
the column LP's source-bank tail by the shared segment-copy program.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RationalArithmeticBounds

/-- A uniform height for the stored sums, including the common increment. -/
def capVectorHeight (n H : ℕ) : ℕ :=
  2 * (cap n H) * (cap n H)

theorem rowPriceCap_store_height {n H : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ) (M : ℚ)
    (hH : 1 ≤ H)
    (hY : ∀ i g, Height (Y i g) H)
    (hq : ∀ g, Height (q g) H)
    (hExtra : Height (M * selectedDeficit Y q) H)
    (i : Fin n) :
    Height (rowPriceCap Y q M i) (capVectorHeight n H) := by
  have hPrice : Height (∑ g : Fin n, q g * Y i g) (cap n H) := by
    simpa only [prefix_ofFn] using
      prefix_height (List.ofFn q) (List.ofFn (Y i))
        n H n hH (by simp) (by simp) le_rfl
        (by intro r hr; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hr; exact hq g)
        (by intro r hr; obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hr; exact hY i g)
  have hExtraCap := height_mono _ hExtra (cap_ge n H hH).2
  simpa [rowPriceCap, capVectorHeight] using
    height_add (∑ g : Fin n, q g * Y i g)
      (M * selectedDeficit Y q) (cap n H) (cap n H)
      hPrice hExtraCap

/-- State of the cap-vector loop at the current buyer. -/
def CapVectorInvariant {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (q : Fin n → ℚ) (M : ℚ)
    (σ : Env) : Prop :=
  MatrixRows "fe.recovery.Y" Y σ ∧
  Represents "fe.recovery.q" (List.ofFn q) σ ∧
  Value "fe.column.extra" (M * selectedDeficit Y q) σ ∧
  Represents "fe.column.cap"
    (Lax109476Proofs.RamCenterUpdate.filled
      (rowPriceCap Y q M) (σ.vars "fe.column.agent")) σ ∧
  σ.vars "fe.column.agent" ≤ n ∧ σ.vars "fe.n" = n

/-- Store the current row cap in the corresponding vector coordinate. -/
def capVectorStep : Com :=
  .seq rowPriceCapRAM
    (.seq (.assign "vec.i" (.var "fe.column.agent"))
      (.seq (storeReduced "fe.column.cap")
        (.assign "fe.column.agent"
          (.add (.var "fe.column.agent") (.lit 1)))))

def capVectorLoop : Com :=
  .seq (.assign "fe.column.agent" (.lit 0))
    (.while (.lt (.var "fe.column.agent") (.var "fe.n"))
      capVectorStep)

theorem capVectorStep_spec {n H : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ) (B : ℕ)
    (hH : 1 ≤ H)
    (hY : ∀ i g, Height (Y i g) H)
    (hq : ∀ g, Height (q g) H)
    (hExtra : Height (M * selectedDeficit Y q) H)
    (hDim : n * n + n + 1 < B)
    (hArithmetic : 2 * (cap n H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => CapVectorInvariant Y q M σ ∧
        σ.vars "fe.column.agent" < n)
      capVectorStep
      (fun σ τ => CapVectorInvariant Y q M τ ∧
        τ.vars "fe.column.agent" = σ.vars "fe.column.agent" + 1)
      (rowPriceCapCost n H + 19) := by
  have hB : 1 < B := by nlinarith
  have hStoreB : capVectorHeight n H < B := by
    dsimp [capVectorHeight]
    nlinarith
  intro σ ⟨⟨hYσ, hqσ, hExtraσ, hCaps, hCursor, hnσ⟩, hLt⟩
  let i : Fin n := ⟨σ.vars "fe.column.agent", hLt⟩
  obtain ⟨υ, hCompute, hFraction, hArrays, _, hnυ, hCursorυ⟩ :=
    (rowPriceCapRAM_spec Y q M i B hH hY hq hExtra hDim hArithmetic)
      σ ⟨hYσ, hqσ, hExtraσ, hnσ, rfl⟩
  have hCapsυ : Represents "fe.column.cap"
      (Lax109476Proofs.RamCenterUpdate.filled
        (rowPriceCap Y q M) i.val) υ := by
    simpa only [Represents, hArrays] using hCaps
  have hiB : i.val < B := by have := i.isLt; omega
  let θ := υ.setVar "vec.i" i.val
  have hSetIndex : Run B
      (.assign "vec.i" (.var "fe.column.agent")) υ θ 2 := by
    simpa [θ, Expr.size, hCursorυ] using
      Run.assign (evalB_var (B := B) (σ := υ)
        (x := "fe.column.agent") (hCursorυ ▸ hiB))
  have hHeight := rowPriceCap_store_height Y q M hH hY hq hExtra i
  obtain ⟨ξ, hStore, hStored⟩ :=
    (storeReduced_spec B "fe.column.cap"
      (Lax109476Proofs.RamCenterUpdate.filled
        (rowPriceCap Y q M) i.val)
      (rowPriceCap Y q M i) i.val
      (by simp [Lax109476Proofs.RamCenterUpdate.filled])
      hB hiB (hHeight.1.trans_lt hStoreB)
      (hHeight.2.trans_lt hStoreB))
      θ ⟨by simpa [θ, Represents] using hCapsυ,
        by simp [θ],
        by simpa [θ, Lax109476Proofs.RamRational.FractionOutput] using hFraction⟩
  have hCursorξ : ξ.vars "fe.column.agent" = i.val :=
    (hStore.frame_var _ (by decide)).trans
      (by simpa [θ] using hCursorυ)
  have hNextB : i.val + 1 < B := by have := i.isLt; omega
  let τ := ξ.setVar "fe.column.agent" (i.val + 1)
  have hInc : Run B
      (.assign "fe.column.agent"
        (.add (.var "fe.column.agent") (.lit 1))) ξ τ 4 := by
    simpa [τ, Expr.size, hCursorξ, Bop.apply_add] using
      Run.assign (evalB_bin (op := .add)
        (evalB_var (B := B) (σ := ξ)
          (x := "fe.column.agent") (hCursorξ ▸ hiB))
        (evalB_lit hB) (by simpa only [hCursorξ, Bop.apply_add] using hNextB))
  have hRun : Run B capVectorStep σ τ (rowPriceCapCost n H + 19) := by
    simpa [capVectorStep, Nat.add_assoc] using
      hCompute.seq (hSetIndex.seq (hStore.seq hInc))
  have hNext : Represents "fe.column.cap"
      (Lax109476Proofs.RamCenterUpdate.filled
        (rowPriceCap Y q M) (i.val + 1)) ξ := by
    rw [← Lax109476Proofs.RamCenterUpdate.filled_step]
    simpa only [List.getElem_ofFn, Fin.eta] using hStored
  refine ⟨τ, hRun, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    simpa only [Slice,
      hRun.frame_arr ("fe.recovery.Y" ++ ".s") (by decide),
      hRun.frame_arr ("fe.recovery.Y" ++ ".n") (by decide),
      hRun.frame_arr ("fe.recovery.Y" ++ ".d") (by decide)] using hYσ j
  · rcases hqσ with ⟨hs, hn, hd⟩
    exact ⟨(hRun.frame_arr _ (by decide)).trans hs,
      (hRun.frame_arr _ (by decide)).trans hn,
      (hRun.frame_arr _ (by decide)).trans hd⟩
  · simpa only [Value,
      hRun.frame_var ("fe.column.extra" ++ ".s") (by decide),
      hRun.frame_var ("fe.column.extra" ++ ".n") (by decide),
      hRun.frame_var ("fe.column.extra" ++ ".d") (by decide)] using hExtraσ
  · simpa [τ, Represents] using hNext
  · change i.val + 1 ≤ n
    exact i.isLt
  · exact (hRun.frame_var "fe.n" (by decide)).trans hnσ
  · simp [τ, i]

/-- The full vector of actual row caps is calculated in a counted loop. -/
theorem capVectorLoop_spec {n H : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ) (B : ℕ)
    (hH : 1 ≤ H)
    (hY : ∀ i g, Height (Y i g) H)
    (hq : ∀ g, Height (q g) H)
    (hExtra : Height (M * selectedDeficit Y q) H)
    (hDim : n * n + n + 1 < B)
    (hArithmetic : 2 * (cap n H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => MatrixRows "fe.recovery.Y" Y σ ∧
        Represents "fe.recovery.q" (List.ofFn q) σ ∧
        Value "fe.column.extra" (M * selectedDeficit Y q) σ ∧
        Represents "fe.column.cap" (List.replicate n 0) σ ∧
        σ.vars "fe.n" = n)
      capVectorLoop
      (fun _ τ => Represents "fe.column.cap"
          (List.ofFn (rowPriceCap Y q M)) τ ∧
        MatrixRows "fe.recovery.Y" Y τ ∧
        Represents "fe.recovery.q" (List.ofFn q) τ ∧
        Value "fe.column.extra" (M * selectedDeficit Y q) τ ∧
        τ.vars "fe.n" = n)
      ((rowPriceCapCost n H + 19 + 4) * n + 6) := by
  have hLoop := Spec.forRangeZero "fe.column.agent" "fe.n"
    (CapVectorInvariant Y q M) n (rowPriceCapCost n H + 19)
    (by omega : n < B)
    (fun _ h => h.2.2.2.2.1)
    (fun _ h => h.2.2.2.2.2)
    (capVectorStep_spec Y q M B hH hY hq hExtra hDim hArithmetic)
  refine (hLoop.pre ?_).post ?_
  · intro σ ⟨hYσ, hqσ, hExtraσ, hZero, hnσ⟩
    exact ⟨hYσ, hqσ, hExtraσ,
      by simpa [Represents, Lax109476Proofs.RamCenterUpdate.filled_zero] using hZero,
      Nat.zero_le n, hnσ⟩
  · intro σ τ _ ⟨hInv, hCursor⟩
    rcases hInv with ⟨hYτ, hqτ, hExtraτ, hCaps, _, hnτ⟩
    exact ⟨by simpa [hCursor,
        Lax109476Proofs.RamCenterUpdate.filled_done] using hCaps,
      hYτ, hqτ, hExtraτ, hnτ⟩

end SourceColumnLP
end FairDivision.FE.Hardness
