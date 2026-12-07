import Lax109476Proofs.RamCopy
import Lax109476Proofs.RamCenterUpdate
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Copy a rational prefix into a larger recovery bank

The three Section 4 LP source banks begin with a row-major matrix and
reserve a short tail for utilities, prices, caps, or a budget.  This
single fixed copy loop fills a prefix of any such bank, leaving the
reserved tail zero.  The source and destination are arbitrary disjoint
rational arrays.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalBankPrefixCopy

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- Exact prefix after `k` copies, followed by the untouched zero tail. -/
def filled {n : ℕ} (v : Fin n → ℚ) (tail k : ℕ) : List ℚ :=
  Lax109476Proofs.RamCenterUpdate.filled v k ++
    List.replicate tail 0

theorem filled_length {n : ℕ} (v : Fin n → ℚ)
    (tail k : ℕ) : (filled v tail k).length = n + tail := by
  simp [filled, Lax109476Proofs.RamCenterUpdate.filled]

theorem filled_zero {n : ℕ} (v : Fin n → ℚ) (tail : ℕ) :
    filled v tail 0 = List.replicate (n + tail) 0 := by
  rw [filled,Lax109476Proofs.RamCenterUpdate.filled_zero,List.replicate_add]

theorem filled_done {n : ℕ} (v : Fin n → ℚ) (tail : ℕ) :
    filled v tail n = List.ofFn v ++ List.replicate tail 0 := by
  simp [filled, Lax109476Proofs.RamCenterUpdate.filled_done]

private theorem set_append_left {α : Type*}
    (xs ys : List α) (i : ℕ) (q : α) (hi : i < xs.length) :
    (xs ++ ys).set i q = xs.set i q ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => simp
      | succ i =>
          have hi' : i < xs.length := by simpa using hi
          simpa using congrArg (List.cons x) (ih i hi')

theorem filled_step {n : ℕ} (v : Fin n → ℚ)
    (tail : ℕ) (i : Fin n) :
    (filled v tail i.val).set i.val (v i) =
      filled v tail (i.val + 1) := by
  unfold filled
  rw [set_append_left _ _ i.val (v i)
    (by simp [Lax109476Proofs.RamCenterUpdate.filled])]
  rw [Lax109476Proofs.RamCenterUpdate.filled_step]

/-- Source representation and exact partially filled target. -/
def Invariant {n : ℕ} (a b : String)
    (v : Fin n → ℚ) (tail : ℕ) (σ : Env) : Prop :=
  Represents a (List.ofFn v) σ ∧
  Represents b (filled v tail (σ.vars "copy.i")) σ ∧
  σ.vars "copy.i" ≤ n ∧ σ.vars "vec.n" = n

/-- The command is independent of the source length and tail length. -/
def copyPrefix (a b : String) : Com :=
  Lax109476Proofs.RamCopy.copyLoop a b

/-- One source coordinate updates the corresponding bank prefix cell. -/
theorem copyStep_spec {n : ℕ}
    (a b : String) (v : Fin n → ℚ) (tail B H : ℕ)
    (h1 : 1 < B) (hnB : n < B) (hHB : H < B)
    (hv : ∀ i, Height (v i) H)
    (hab : Lax109476Proofs.RamCopy.Disjoint a b) :
    Spec B
      (fun σ => Invariant a b v tail σ ∧
        σ.vars "copy.i" < n)
      (Lax109476Proofs.RamCopy.copyStep a b)
      (fun σ τ => Invariant a b v tail τ ∧
        τ.vars "copy.i" = σ.vars "copy.i" + 1) 34 := by
  intro σ ⟨⟨hSource, hBank, hCursor, hLimit⟩, hLt⟩
  let i : Fin n := ⟨σ.vars "copy.i", hLt⟩
  have hSourceIndex : i.val < (List.ofFn v).length := by simp
  have hBankIndex : i.val < (filled v tail i.val).length := by
    rw [filled_length]
    omega
  have hValue : Height (List.ofFn v)[i.val] H := by
    simpa using hv i
  obtain ⟨υ, hCopy, hBankυ, hSourceυ⟩ :=
    (Lax109476Proofs.RamCopy.copyCoordinate_spec
      B H i.val a b (List.ofFn v) (filled v tail i.val)
      hSourceIndex hBankIndex (i.isLt.trans hnB)
      h1 hHB hValue hab)
      σ ⟨hSource, by simpa [i] using hBank, rfl⟩
  have hCursorυ : υ.vars "copy.i" = i.val :=
    (hCopy.frame_var "copy.i" (by
      simp [Lax109476Proofs.RamCopy.copyCoordinate,
        Lax109476Proofs.RamCopy.leftToResult,
        loadLeft, storeReduced, Com.wvars])).trans rfl
  have hLimitυ : υ.vars "vec.n" = n :=
    (hCopy.frame_var "vec.n" (by
      simp [Lax109476Proofs.RamCopy.copyCoordinate,
        Lax109476Proofs.RamCopy.leftToResult,
        loadLeft, storeReduced, Com.wvars])).trans hLimit
  have hNextB : i.val + 1 < B :=
    lt_of_le_of_lt i.isLt hnB
  have hInc : Run B
      (.assign "copy.i" (.add (.var "copy.i") (.lit 1)))
      υ (υ.setVar "copy.i" (i.val + 1)) 4 := by
    exact Run.assign (by
      simpa [hCursorυ, Bop.apply_add] using
        (evalB_bin (op := .add)
          (evalB_var (B := B) (σ := υ) (x := "copy.i")
            (by rw [hCursorυ]; exact i.isLt.trans hnB))
          (evalB_lit h1)
          (by simpa [hCursorυ, Bop.apply_add] using hNextB)))
  have hNext : Represents b (filled v tail (i.val + 1)) υ := by
    rw [← filled_step v tail i]
    simpa only [List.getElem_ofFn, Fin.eta] using hBankυ
  refine ⟨_, hCopy.seq hInc, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [Represents, arrs_setVar] using hSourceυ
  · simpa only [Represents, arrs_setVar,
      vars_setVar, ite_true] using hNext
  · change i.val + 1 ≤ n
    exact i.isLt
  · simpa using hLimitυ
  · simp [i]

/-- Fill a rational prefix while preserving every reserved tail cell. -/
theorem copyPrefix_spec {n : ℕ}
    (a b : String) (v : Fin n → ℚ) (tail B H : ℕ)
    (h1 : 1 < B) (hnB : n < B) (hHB : H < B)
    (hv : ∀ i, Height (v i) H)
    (hab : Lax109476Proofs.RamCopy.Disjoint a b) :
    Spec B
      (fun σ => Represents a (List.ofFn v) σ ∧
        Represents b (List.replicate (n + tail) 0) σ ∧
        σ.vars "vec.n" = n)
      (copyPrefix a b)
      (fun _ τ => Represents a (List.ofFn v) τ ∧
        Represents b (List.ofFn v ++ List.replicate tail 0) τ ∧
        τ.vars "vec.n" = n)
      (38 * n + 6) := by
  have hLoop := Spec.forRangeZero "copy.i" "vec.n"
    (Invariant a b v tail) n 34 hnB
    (fun _ h => h.2.2.1) (fun _ h => h.2.2.2)
    (copyStep_spec a b v tail B H h1 hnB hHB hv hab)
  refine (hLoop.pre ?_).post ?_
  · intro σ ⟨hSource, hZero, hLimit⟩
    simp_all [Invariant, Represents, filled_zero]
  · intro σ τ _ ⟨hInv, hCursor⟩
    refine ⟨hInv.1, ?_, hInv.2.2.2⟩
    simpa [hCursor, filled_done] using hInv.2.1

end RationalBankPrefixCopy
end FairDivision.FE.Hardness
