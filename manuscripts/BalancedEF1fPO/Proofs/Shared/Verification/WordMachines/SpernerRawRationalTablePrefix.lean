import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawRationalTableBlocks
import Mathlib.Tactic

/-!
# Prefix invariant for a uniform row-major valuation reader

A fixed counted machine overwrites one zero cell per framed rational
entry. Its ghost invariant consists of the values already decoded and
a zero suffix. These list facts make the entry reader reusable with a
runtime count rather than an unrolled source program.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawRationalTablePrefix

/-- The next zero cell lies exactly at the length of the decoded prefix. -/
theorem set_next_zero_cell
    («prefix» rest : List ℚ) (q : ℚ) :
    («prefix» ++ List.replicate (rest.length + 1) 0).set
      «prefix».length q =
      («prefix» ++ [q]) ++ List.replicate rest.length 0 := by
  induction «prefix» with
  | nil => simp [List.replicate_succ]
  | cons x xs ih =>
      simpa [List.set, List.append_assoc] using ih

/-- The initial and terminal forms of the prefix invariant. -/
theorem zero_prefix (entries : List ℚ) :
    ([] : List ℚ) ++ List.replicate entries.length 0 =
      List.replicate entries.length 0 := by simp

theorem full_prefix (entries : List ℚ) :
    entries ++ List.replicate 0 (0 : ℚ) = entries := by simp

/-- The symbolic input suffix retains the exact next framed block. -/
theorem next_entry_block
    (symbols : List (Bool ⊕ Bool))
    (rest : List (List (Bool ⊕ Bool)))
    (tail : List Bool) :
    FairDivision.FE.Hardness.HZPriceTableRAM.entryBlocksBits
      (symbols :: rest) ++ tail =
    FairDivision.FE.Hardness.HZTaggedEntryLoopRAM.framedEntryBits
      symbols
      (FairDivision.FE.Hardness.HZPriceTableRAM.entryBlocksBits
        rest ++ tail) := by
  simp [FairDivision.FE.Hardness.HZPriceTableRAM.entryBlocksBits,
    FairDivision.FE.Hardness.HZTaggedEntryLoopRAM.framedEntryBits,
    List.append_assoc]

end FairDivision.FE.SpernerRawRationalTablePrefix
