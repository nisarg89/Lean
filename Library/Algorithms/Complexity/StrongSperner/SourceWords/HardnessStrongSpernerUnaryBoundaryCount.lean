import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryPointBits
import Mathlib.Tactic

/-!
# Boundary faces in the manuscript's unary count convention

A unary block with zero or one `one` bit denotes the lower grid face.
Only a block with all `M` digits one denotes the upper face. These are
the two Boolean tests used by the concrete boundary-correction circuit.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The lower boundary is exactly the two smallest unary counts. -/
theorem unaryGridCoord_lower_iff_count_le_one
    {M : ℕ} (hM : 2 ≤ M)
    (bits : Fin M → PureValue) :
    (unaryGridCoord hM bits).val = 0 ↔
      unaryOneCount bits ≤ 1 := by
  unfold unaryGridCoord
  dsimp
  constructor <;> intro h <;> omega

/-- The upper boundary is exactly the all-one unary count. -/
theorem unaryGridCoord_upper_iff_count_eq_M
    {M : ℕ} (hM : 2 ≤ M)
    (bits : Fin M → PureValue) :
    (unaryGridCoord hM bits).val = M - 1 ↔
      unaryOneCount bits = M := by
  have hcount : unaryOneCount bits ≤ M := by
    unfold unaryOneCount
    simpa using Finset.card_filter_le
      (Finset.univ : Finset (Fin M))
      (fun j => bits j = PureValue.one)
  unfold unaryGridCoord
  dsimp
  constructor <;> intro h <;> omega

/-- A Boolean unary block satisfies the same two boundary tests. -/
theorem unaryBooleanGridCoord_lower_iff
    {M : ℕ} (hM : 2 ≤ M)
    (bits : Fin M → Bool) :
    (unaryBooleanGridCoord hM bits).val = 0 ↔
      unaryOneCount (fun j => pureBit (bits j)) ≤ 1 := by
  exact unaryGridCoord_lower_iff_count_le_one hM
    (fun j => pureBit (bits j))

/-- A Boolean unary block is at the upper boundary precisely when
its one-count is `M`. -/
theorem unaryBooleanGridCoord_upper_iff
    {M : ℕ} (hM : 2 ≤ M)
    (bits : Fin M → Bool) :
    (unaryBooleanGridCoord hM bits).val = M - 1 ↔
      unaryOneCount (fun j => pureBit (bits j)) = M := by
  exact unaryGridCoord_upper_iff_count_eq_M hM
    (fun j => pureBit (bits j))

end FairDivision.FE.Hardness
