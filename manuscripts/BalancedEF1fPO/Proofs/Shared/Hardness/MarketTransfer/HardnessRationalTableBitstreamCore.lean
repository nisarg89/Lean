import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalTableWriterRAM
import ArithmeticPrograms.Rational.RationalTableBitstream
import Mathlib.Tactic

/-!
# Generic row-major rational-table output identity

These declarations and proofs are moved unchanged from
`HardnessRationalTableBitstreamBridge`. The generic physical table writer
uses no copied-market construction. The old bridge imports this core and
retains its copied-goods/chores specializations under the same public names.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open LiteralBitEmitterRAM RationalTableWriterRAM

/-- Flat row-major table entries in the public encoding order. -/
def rowMajorRationalEntries {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : List ℚ :=
  (List.finRange n).flatMap fun i =>
    (List.finRange m).map (v i)

private theorem tableBitWords_flatMap {α : Type*}
    (xs : List α) (f : α → List ℚ) :
    tableBitWords (xs.flatMap f) =
      xs.flatMap (fun x => tableBitWords (f x)) := by
  exact List.flatMap_assoc

private theorem tableBitWords_map {α : Type*}
    (xs : List α) (f : α → ℚ) :
    tableBitWords (xs.map f) =
      bitWords (xs.flatMap fun x =>
        FairDivision.FE.rationalEntryBits (f x)) := by
  simp only [tableBitWords, bitWords, List.flatMap_map, List.map_flatMap]

private theorem bitWords_flatMap {α : Type*}
    (xs : List α) (f : α → List Bool) :
    bitWords (xs.flatMap f) =
      xs.flatMap (fun x => bitWords (f x)) := by
  exact List.map_flatMap

/-- A rectangular public table has exactly one flat entry per
agent-item pair. -/
theorem rowMajorRationalEntries_length
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    (rowMajorRationalEntries v).length = n * m := by
  have hrows : ∀ is : List (Fin n),
      (is.flatMap fun i => (List.finRange m).map (v i)).length =
        is.length * m := by
    intro is
    induction is with
    | nil => simp
    | cons i rest ih =>
        simp [ih, Nat.add_mul, Nat.add_comm]
  simpa [rowMajorRationalEntries] using hrows (List.finRange n)

/-- The generic represented-array writer's output is exactly the
natural-word image of the public rational-table body. -/
theorem rowMajorRationalEntries_bitWords
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    tableBitWords (rowMajorRationalEntries v) =
      bitWords (FairDivision.FE.rationalTableBits v) := by
  unfold rowMajorRationalEntries FairDivision.FE.rationalTableBits
  rw [tableBitWords_flatMap]
  simp only [tableBitWords_map]
  exact (bitWords_flatMap (List.finRange n)
    (fun i => (List.finRange m).flatMap fun g =>
      FairDivision.FE.rationalEntryBits (v i g))).symm

end FairDivision.FE.Hardness
