import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalBankPrefixCopyRAM
import Lax109476Proofs.RamIndexedCopy
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Offset rational-vector copies for the recovery LP banks

After the matrix prefix has been filled, prices and computed utility
or cap vectors occupy contiguous bank tails.  The fixed command here
copies one represented vector at a register-supplied offset, preserving
the already filled prefix and the remaining reserved cells.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalBankSegmentCopy

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- The bank after copying the first `k` cells of the current segment. -/
def filled {n : ℕ} («prefix» : List ℚ)
    (v : Fin n → ℚ) (tail k : ℕ) : List ℚ :=
  «prefix» ++ RationalBankPrefixCopy.filled v tail k

theorem filled_length {n : ℕ} («prefix» : List ℚ)
    (v : Fin n → ℚ) (tail k : ℕ) :
    (filled «prefix» v tail k).length =
      «prefix».length + n + tail := by
  simp [filled, RationalBankPrefixCopy.filled_length,
    Nat.add_assoc]

theorem filled_zero {n : ℕ} («prefix» : List ℚ)
    (v : Fin n → ℚ) (tail : ℕ) :
    filled «prefix» v tail 0 =
      «prefix» ++ List.replicate (n + tail) 0 := by
  rw [filled, RationalBankPrefixCopy.filled_zero]

theorem filled_done {n : ℕ} («prefix» : List ℚ)
    (v : Fin n → ℚ) (tail : ℕ) :
    filled «prefix» v tail n =
      «prefix» ++ List.ofFn v ++ List.replicate tail 0 := by
  rw [filled, RationalBankPrefixCopy.filled_done]
  simp [List.append_assoc]

private theorem set_append_right {α : Type*}
    (xs ys : List α) (i : ℕ) (q : α) :
    (xs ++ ys).set (xs.length + i) q =
      xs ++ ys.set i q := by
  simpa only [Nat.add_sub_cancel_left] using
    (List.set_append_right (s := xs) (t := ys) (xs.length + i) q
      (Nat.le_add_right _ _))

theorem filled_step {n : ℕ} («prefix» : List ℚ)
    (v : Fin n → ℚ) (tail : ℕ) (i : Fin n) :
    (filled «prefix» v tail i.val).set
        («prefix».length + i.val) (v i) =
      filled «prefix» v tail (i.val + 1) := by
  unfold filled
  rw [set_append_right, RationalBankPrefixCopy.filled_step]

/-- Source and target representations and the three outer-loop fields. -/
def Invariant {n : ℕ} (a b : String)
    («prefix» : List ℚ) (v : Fin n → ℚ) (tail : ℕ)
    (σ : Env) : Prop :=
  Represents a (List.ofFn v) σ ∧
  Represents b (filled «prefix» v tail (σ.vars "copy.i")) σ ∧
  σ.vars "copy.i" ≤ n ∧
  σ.vars "vec.n" = n ∧
  σ.vars "bank.offset" = «prefix».length

/-- The source index and destination offset are held separately. -/
def copyStep (a b : String) : Com :=
  .seq (.assign "vec.i" (.var "copy.i"))
    (.seq (.assign "copy.target"
      (.add (.var "bank.offset") (.var "copy.i")))
      (.seq (Lax109476Proofs.RamIndexedCopy.copyAt a b)
        (.assign "copy.i"
          (.add (.var "copy.i") (.lit 1)))))

def copySegment (a b : String) : Com :=
  .seq (.assign "copy.i" (.lit 0))
    (.while (.lt (.var "copy.i") (.var "vec.n"))
      (copyStep a b))

theorem copyStep_spec {n : ℕ}
    (a b : String) («prefix» : List ℚ)
    (v : Fin n → ℚ) (tail B H : ℕ)
    (h1 : 1 < B) (hnB : «prefix».length + n < B)
    (hHB : H < B) (hv : ∀ i, Height (v i) H)
    (hab : Lax109476Proofs.RamCopy.Disjoint a b) :
    Spec B
      (fun σ => Invariant a b «prefix» v tail σ ∧
        σ.vars "copy.i" < n)
      (copyStep a b)
      (fun σ τ => Invariant a b «prefix» v tail τ ∧
        τ.vars "copy.i" = σ.vars "copy.i" + 1) 40 := by
  intro σ ⟨⟨hSource, hBank, hCursor,
    hLimit, hOffset⟩, hLt⟩
  let i : Fin n := ⟨σ.vars "copy.i", hLt⟩
  have hiB : i.val < B := by have := i.isLt; omega
  have hjB : «prefix».length + i.val < B := by
    have := i.isLt
    omega
  let υ := σ.setVar "vec.i" i.val
  have hIndex : Run B (.assign "vec.i" (.var "copy.i"))
      σ υ 2 := by
    simpa [υ, Expr.size, i] using
      Run.assign (evalB_var (B := B) (σ := σ)
        (x := "copy.i") (by simpa [i] using hiB))
  let θ := υ.setVar "copy.target" («prefix».length + i.val)
  have hTarget : Run B
      (.assign "copy.target"
        (.add (.var "bank.offset") (.var "copy.i")))
      υ θ 4 := by
    have hOffsetυ : υ.vars "bank.offset" = «prefix».length := by
      simpa [υ] using hOffset
    have hCursorυ : υ.vars "copy.i" = i.val := by simp [υ, i]
    simpa [θ, Expr.size, hOffsetυ, hCursorυ,
      Bop.apply_add] using
      Run.assign (evalB_bin (op := .add)
        (evalB_var (B := B) (σ := υ)
          (x := "bank.offset") (by rw [hOffsetυ]; omega))
        (evalB_var (B := B) (σ := υ)
          (x := "copy.i") (hCursorυ ▸ hiB))
        (by simpa only [Bop.apply_add, hOffsetυ, hCursorυ] using hjB))
  have hSourceθ : Represents a (List.ofFn v) θ := by
    simpa [θ, υ, Represents] using hSource
  have hBankθ : Represents b (filled «prefix» v tail i.val) θ := by
    simpa [θ, υ, Represents, i] using hBank
  have hi : i.val < (List.ofFn v).length := by simp
  have hj : «prefix».length + i.val <
      (filled «prefix» v tail i.val).length := by
    rw [filled_length]
    have := i.isLt
    omega
  have hValue : Height (List.ofFn v)[i.val] H := by
    simpa using hv i
  obtain ⟨ξ, hCopy, hBankξ, hSourceξ, _, _⟩ :=
    (Lax109476Proofs.RamIndexedCopy.copyAt_spec
      B H i.val («prefix».length + i.val) a b
      (List.ofFn v) (filled «prefix» v tail i.val)
      hi hj hiB hjB h1 hHB hValue hab)
      θ ⟨hSourceθ, hBankθ, by simp [θ, υ], by simp [θ]⟩
  have hCursorξ : ξ.vars "copy.i" = i.val :=
    (hCopy.frame_var "copy.i" (by
      simp [Lax109476Proofs.RamIndexedCopy.copyAt,
        Lax109476Proofs.RamCopy.leftToResult,
        loadLeft, storeReduced, Com.wvars])).trans
        (by simp [θ, υ, i])
  have hNextB : i.val + 1 < B := by have := i.isLt; omega
  let τ := ξ.setVar "copy.i" (i.val + 1)
  have hInc : Run B
      (.assign "copy.i" (.add (.var "copy.i") (.lit 1)))
      ξ τ 4 := by
    simpa [τ, Expr.size, hCursorξ, Bop.apply_add] using
      Run.assign (evalB_bin (op := .add)
        (evalB_var (B := B) (σ := ξ)
          (x := "copy.i") (hCursorξ ▸ hiB))
        (evalB_lit h1)
        (by simpa only [Bop.apply_add, hCursorξ] using hNextB))
  have hNext : Represents b
      (filled «prefix» v tail (i.val + 1)) ξ := by
    rw [← filled_step «prefix» v tail i]
    simpa only [List.getElem_ofFn, Fin.eta] using hBankξ
  have hRun : Run B (copyStep a b) σ τ 40 := by
    simpa [copyStep] using
      hIndex.seq (hTarget.seq (hCopy.seq hInc))
  refine ⟨τ, hRun, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [τ, Represents] using hSourceξ
  · simpa [τ, Represents] using hNext
  · change i.val + 1 ≤ n
    exact i.isLt
  · exact (hRun.frame_var "vec.n" (by
      simp [copyStep, Lax109476Proofs.RamIndexedCopy.copyAt,
        Lax109476Proofs.RamCopy.leftToResult,
        loadLeft, storeReduced, Com.wvars])).trans hLimit
  · exact (hRun.frame_var "bank.offset" (by
      simp [copyStep, Lax109476Proofs.RamIndexedCopy.copyAt,
        Lax109476Proofs.RamCopy.leftToResult,
        loadLeft, storeReduced, Com.wvars])).trans hOffset
  · simp [τ, i]

/-- Copy a whole vector to its exact bank offset in linear time. -/
theorem copySegment_spec {n : ℕ}
    (a b : String) («prefix» : List ℚ)
    (v : Fin n → ℚ) (tail B H : ℕ)
    (h1 : 1 < B) (hnB : «prefix».length + n < B)
    (hHB : H < B) (hv : ∀ i, Height (v i) H)
    (hab : Lax109476Proofs.RamCopy.Disjoint a b) :
    Spec B
      (fun σ => Represents a (List.ofFn v) σ ∧
        Represents b
          («prefix» ++ List.replicate (n + tail) 0) σ ∧
        σ.vars "vec.n" = n ∧
        σ.vars "bank.offset" = «prefix».length)
      (copySegment a b)
      (fun _ τ => Represents a (List.ofFn v) τ ∧
        Represents b
          («prefix» ++ List.ofFn v ++ List.replicate tail 0) τ ∧
        τ.vars "vec.n" = n ∧
        τ.vars "bank.offset" = «prefix».length)
      (44 * n + 6) := by
  have hLoop := Spec.forRangeZero "copy.i" "vec.n"
    (Invariant a b «prefix» v tail) n 40 (by omega : n < B)
    (fun _ h => h.2.2.1) (fun _ h => h.2.2.2.1)
    (copyStep_spec a b «prefix» v tail B H h1 hnB hHB hv hab)
  refine (hLoop.pre ?_).post ?_
  · intro σ ⟨hSource, hZero, hLimit, hOffset⟩
    simp_all [Invariant, Represents, filled_zero]
  · intro σ τ _ ⟨hInv, hCursor⟩
    exact ⟨hInv.1, by
      simpa [hCursor, filled_done] using hInv.2.1,
      hInv.2.2.2.1, hInv.2.2.2.2⟩

end RationalBankSegmentCopy
end FairDivision.FE.Hardness
