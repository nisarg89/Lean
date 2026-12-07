import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPDescriptor
import Lax109476Proofs.RamRationalScalars
import Lax109476Proofs.RamFractionInterface
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# The common expenditure increment in the column LP

The row cap is its original expenditure plus `M * selectedDeficit`.
This file uses the imported exact rational multiplication and scalar
register interface to compute and retain that shared increment once.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- Read the cap and deficit, multiply, retain the canonical result. -/
def columnExtraRAM : Com :=
  .seq (readLeft "fe.column.M")
    (.seq (readRight "fe.column.deficit")
      (.seq Lax109476Proofs.RamRational.multiplyFraction
        (save "fe.column.extra")))

/-- The shared row-cap increment is obtained by the existing rational
primitive, with both original scalar inputs preserved. -/
theorem columnExtraRAM_spec
    (M D : ℚ) (B H : ℕ)
    (hArithmetic : 2 * H ^ 2 + 3 < B)
    (hM : Height M H) (hD : Height D H) :
    Spec B
      (fun σ => Value "fe.column.M" M σ ∧
        Value "fe.column.deficit" D σ)
      columnExtraRAM
      (fun _ τ => Value "fe.column.extra" (M * D) τ ∧
        Value "fe.column.M" M τ ∧
        Value "fe.column.deficit" D τ)
      (72 * H.size + 82) := by
  have hB : 1 < B := by nlinarith
  have hHB : H < B := by nlinarith
  have hProduct := height_mul M D H H hM hD
  have hProductB : H * H < B := by nlinarith
  intro σ ⟨hMσ, hDσ⟩
  obtain ⟨υ, hReadM, hLeft⟩ :=
    (readLeft_spec B "fe.column.M" M hB
      (hM.1.trans_lt hHB) (hM.2.trans_lt hHB)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) σ hMσ
  have hDυ : Value "fe.column.deficit" D υ := by
    simpa only [Value,
      hReadM.frame_var ("fe.column.deficit" ++ ".s") (by decide),
      hReadM.frame_var ("fe.column.deficit" ++ ".n") (by decide),
      hReadM.frame_var ("fe.column.deficit" ++ ".d") (by decide)] using hDσ
  obtain ⟨θ, hReadD, hRight⟩ :=
    (readRight_spec B "fe.column.deficit" D hB
      (hD.1.trans_lt hHB) (hD.2.trans_lt hHB)
      (by
        intro s hs t ht
        simp [Lax109476Proofs.RamCopy.suffixes] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) υ hDυ
  have hLeftθ : LeftValue M θ := by
    simpa only [LeftValue,
      hReadD.frame_var "left.s" (by decide),
      hReadD.frame_var "left.n" (by decide),
      hReadD.frame_var "left.d" (by decide)] using hLeft
  obtain ⟨ξ, hMultiply, hFraction⟩ :=
    (multiply_spec B H M D hArithmetic hM hD)
      θ ⟨hLeftθ, hRight⟩
  obtain ⟨τ, hSave, hExtra⟩ :=
    (save_spec B "fe.column.extra" (M * D) hB
      (hProduct.1.trans_lt hProductB)
      (hProduct.2.trans_lt hProductB)
      (by
        intro s hs t ht
        simp at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) ξ hFraction
  have hRun : Run B columnExtraRAM σ τ (72 * H.size + 82) := by
    have cost : 6 + (6 + (72 * H.size + 70)) = 72 * H.size + 82 := by omega
    simpa only [columnExtraRAM, cost] using
      hReadM.seq (hReadD.seq (hMultiply.seq hSave))
  refine ⟨τ, hRun, hExtra, ?_, ?_⟩
  · simpa only [Value,
      hRun.frame_var ("fe.column.M" ++ ".s") (by decide),
      hRun.frame_var ("fe.column.M" ++ ".n") (by decide),
      hRun.frame_var ("fe.column.M" ++ ".d") (by decide)] using hMσ
  · simpa only [Value,
      hRun.frame_var ("fe.column.deficit" ++ ".s") (by decide),
      hRun.frame_var ("fe.column.deficit" ++ ".n") (by decide),
      hRun.frame_var ("fe.column.deficit" ++ ".d") (by decide)] using hDσ

end SourceColumnLP
end FairDivision.FE.Hardness
