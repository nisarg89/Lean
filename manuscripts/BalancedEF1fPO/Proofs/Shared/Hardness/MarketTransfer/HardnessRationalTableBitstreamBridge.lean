import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalTableBitstreamCore
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedIntegerWord
import Mathlib.Tactic

/-!
# The costed table writer emits the public FE row-major body

The executable writer takes one flat list of rationals. The public instance
format is indexed by agent and item. This module states and proves the exact
flattening identity, including for the physical copied goods and chores
markets. Dimension headers remain the separate public header-writer phase.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open LiteralBitEmitterRAM RationalTableWriterRAM

/-- The physical copied-goods body is the generic table writer's
row-major list for precisely the public instance word. -/
theorem expandedCopiedGoodsIntegerWord_body
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    tableBitWords (rowMajorRationalEntries
      (fun i z =>
        (expandedCopiedGoodsIntegerEntry
          (k := k) (Q := Q) (d := d) hT u i z : ℚ))) =
      bitWords (FairDivision.FE.rationalTableBits
        (fun i z =>
          (expandedCopiedGoodsIntegerEntry
            (k := k) (Q := Q) (d := d) hT u i z : ℚ))) :=
  rowMajorRationalEntries_bitWords _

/-- The analogous exact body identity for negative chore utilities. -/
theorem expandedCopiedChoresIntegerWord_body
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    tableBitWords (rowMajorRationalEntries
      (fun i z =>
        (expandedCopiedChoresIntegerEntry
          (k := k) (Q := Q) (d := d) hT u i z : ℚ))) =
      bitWords (FairDivision.FE.rationalTableBits
        (fun i z =>
          (expandedCopiedChoresIntegerEntry
            (k := k) (Q := Q) (d := d) hT u i z : ℚ))) :=
  rowMajorRationalEntries_bitWords _

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

open LiteralBitEmitterRAM RationalTableWriterRAM

/-- Exact header-plus-body decomposition of the copied-goods public
word into the three phases of the physical output program. -/
theorem expandedCopiedGoodsIntegerWord_physicalPhases
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    let A := expandedAgentCount n k T
    bitWords (expandedCopiedGoodsIntegerWord
      (k := k) (Q := Q) (d := d) hT u) =
      bitWords (FairDivision.FE.lengthPrefixedNatBits A) ++
      bitWords (FairDivision.FE.lengthPrefixedNatBits (A * Q)) ++
      tableBitWords (rowMajorRationalEntries
        (fun i z =>
          (expandedCopiedGoodsIntegerEntry
            (k := k) (Q := Q) (d := d) hT u i z : ℚ))) := by
  dsimp [expandedCopiedGoodsIntegerWord,
    FairDivision.FE.rationalInstanceBits]
  rw [rowMajorRationalEntries_bitWords]
  simp [bitWords, List.map_append, List.append_assoc]

/-- Exact header-plus-body decomposition for copied chores. -/
theorem expandedCopiedChoresIntegerWord_physicalPhases
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    let A := expandedAgentCount n k T
    bitWords (expandedCopiedChoresIntegerWord
      (k := k) (Q := Q) (d := d) hT u) =
      bitWords (FairDivision.FE.lengthPrefixedNatBits A) ++
      bitWords (FairDivision.FE.lengthPrefixedNatBits (A * Q)) ++
      tableBitWords (rowMajorRationalEntries
        (fun i z =>
          (expandedCopiedChoresIntegerEntry
            (k := k) (Q := Q) (d := d) hT u i z : ℚ))) := by
  dsimp [expandedCopiedChoresIntegerWord,
    FairDivision.FE.rationalInstanceBits]
  rw [rowMajorRationalEntries_bitWords]
  simp [bitWords, List.map_append, List.append_assoc]

end FairDivision.FE.Hardness
