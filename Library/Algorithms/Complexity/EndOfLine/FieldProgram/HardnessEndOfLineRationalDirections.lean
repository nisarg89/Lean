import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineRationalJunctions
import Mathlib.Tactic

/-!
# Quantitative noncancellation of routed End-of-Line directions

Each segment moves one block. Consecutive segment phases and consecutive
graph edges at a vertex move different blocks. Every convex blend of their
two nonzero directions therefore has a coordinate of magnitude at least
one quarter. A coordinate error of at most one eighth preserves a visible
nonzero displacement. These bounds are uniform in the source bit width.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace RationalDirections

/-- Tangent of one rational interior segment. Its moving block contains
half-unit signed binary differences, and every other block is zero. -/
def tangent {N : ℕ} (u v : Fin N → Bool) (phase : Phase) : Fin 3 → Fin N → ℚ :=
  fun block i => if block = RationalTube.movingBlock phase then
    RationalTube.bit (v i) - RationalTube.bit (u i) else 0

/-- Every nonloop edge has a half-unit tangent coordinate. -/
theorem changing_coordinate {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) :
    ∃ i, |RationalTube.bit (v i) - RationalTube.bit (u i)| = 1 / 2 := by
  have hBit : ∃ i, u i ≠ v i := by
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hBit
  refine ⟨i, ?_⟩
  cases hu : u i <;> cases hv : v i <;>
    simp_all [RationalTube.bit] <;> norm_num

/-- Tangent magnitudes never exceed one half, in any block. -/
theorem tangent_abs_le_half {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (block : Fin 3) (i : Fin N) : |tangent u v phase block i| ≤ 1 / 2 := by
  unfold tangent
  split_ifs
  · cases hu : u i <;> cases hv : v i <;> norm_num [RationalTube.bit, hu, hv]
  · norm_num

/-- A single actual edge direction has a half-unit coordinate. -/
theorem tangent_has_half_coordinate {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v)
    (phase : Phase) : ∃ block i, |tangent u v phase block i| = 1 / 2 := by
  obtain ⟨i, hi⟩ := changing_coordinate u v hne
  exact ⟨RationalTube.movingBlock phase, i, by simpa [tangent] using hi⟩

/-- Convex interpolation between two routed tangents. -/
def blend {N : ℕ} (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (a b : ℚ) : Fin 3 → Fin N → ℚ :=
  fun block i => a * tangent u v phase block i + b * tangent u' v' phase' block i

/-- Two nonzero directions supported on different blocks cannot cancel.
No angle, Euclidean dimension factor, or square root enters the estimate. -/
theorem blend_has_quarter_coordinate {N : ℕ}
    (u v u' v' : Fin N → Bool) (hne : u ≠ v) (hne' : u' ≠ v')
    (phase phase' : Phase)
    (hBlocks : RationalTube.movingBlock phase ≠ RationalTube.movingBlock phase')
    (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hSum : a + b = 1) :
    ∃ block i, 1 / 4 ≤ |blend u v u' v' phase phase' a b block i| := by
  by_cases hLarge : 1 / 2 ≤ a
  · obtain ⟨i, hi⟩ := changing_coordinate u v hne
    refine ⟨RationalTube.movingBlock phase, i, ?_⟩
    have hOther : tangent u' v' phase' (RationalTube.movingBlock phase) i = 0 := by
      simp [tangent, hBlocks]
    rw [blend, hOther, mul_zero, add_zero, abs_mul, abs_of_nonneg ha]
    simp only [tangent, ↓reduceIte]
    rw [hi]
    nlinarith
  · have hLargeB : 1 / 2 ≤ b := by linarith
    obtain ⟨i, hi⟩ := changing_coordinate u' v' hne'
    refine ⟨RationalTube.movingBlock phase', i, ?_⟩
    have hOther : tangent u v phase (RationalTube.movingBlock phase') i = 0 := by
      simp [tangent, Ne.symm hBlocks]
    rw [blend, hOther, mul_zero, zero_add, abs_mul, abs_of_nonneg hb]
    simp only [tangent, ↓reduceIte]
    rw [hi]
    nlinarith

/-- Convex tangent interpolation has the same dimension-independent
one-half upper bound. -/
theorem blend_abs_le_half {N : ℕ}
    (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hSum : a + b = 1)
    (block : Fin 3) (i : Fin N) :
    |blend u v u' v' phase phase' a b block i| ≤ 1 / 2 := by
  calc
    _ ≤ |a * tangent u v phase block i| + |b * tangent u' v' phase' block i| := abs_add_le _ _
    _ = a * |tangent u v phase block i| + b * |tangent u' v' phase' block i| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (1 / 2) + b * (1 / 2) := add_le_add
      (mul_le_mul_of_nonneg_left (tangent_abs_le_half u v phase block i) ha)
      (mul_le_mul_of_nonneg_left (tangent_abs_le_half u' v' phase' block i) hb)
    _ = 1 / 2 := by linarith

/-- At an interior bend of one edge, its two consecutive phase tangents
have a uniform nonzero convex blend. -/
theorem turn_has_quarter_coordinate {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v)
    (phase phase' : Phase) (hTurn :
      (phase = .first ∧ phase' = .middle) ∨ (phase = .middle ∧ phase' = .last))
    (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ block i, 1 / 4 ≤ |blend u v u v phase phase' (1 - t) t block i| := by
  apply blend_has_quarter_coordinate u v u v hne hne phase phase'
  · rcases hTurn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide
  · linarith
  · exact ht0
  · ring

/-- At a balanced graph vertex, incoming and outgoing tangents move the
first and third blocks. Every interpolation remains visibly nonzero,
even for an immediate two-cycle u→v→u. -/
theorem junction_has_quarter_coordinate {N : ℕ}
    (u v w : Fin N → Bool) (hIn : u ≠ v) (hOut : v ≠ w)
    (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ block i, 1 / 4 ≤ |blend u v v w .last .first (1 - t) t block i| := by
  apply blend_has_quarter_coordinate u v v w hIn hOut .last .first
  · decide
  · linarith
  · exact ht0
  · ring

/-- A small restoration/rounding perturbation cannot erase the visible
coordinate of a turn or graph-junction direction. -/
theorem robust_blend_coordinate {N : ℕ}
    (u v u' v' : Fin N → Bool) (hne : u ≠ v) (hne' : u' ≠ v')
    (phase phase' : Phase)
    (hBlocks : RationalTube.movingBlock phase ≠ RationalTube.movingBlock phase')
    (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hSum : a + b = 1)
    (error : Fin 3 → Fin N → ℚ) (hError : ∀ block i, |error block i| ≤ 1 / 8) :
    ∃ block i, 1 / 8 ≤ |blend u v u' v' phase phase' a b block i + error block i| := by
  obtain ⟨block, i, hLarge⟩ :=
    blend_has_quarter_coordinate u v u' v' hne hne' phase phase' hBlocks a b ha hb hSum
  refine ⟨block, i, ?_⟩
  have hTriangle : |blend u v u' v' phase phase' a b block i| ≤
      |blend u v u' v' phase phase' a b block i + error block i| + |error block i| := by
    calc
      _ = |(blend u v u' v' phase phase' a b block i + error block i) - error block i| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have hSmall := hError block i
  linarith

end RationalDirections
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
