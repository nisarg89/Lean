import Algorithms.Complexity.Kuhn.Triangulation.SpernerLatticeN
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerGridVertexBits

/-!
# Polynomial coordinate payload for a Kuhn cell

A CRNT Kuhn cell is determined by its integer base and a permutation of the
simple-root directions. This module counts the binary coordinate payload of
those mathematical fields. An injective fixed-width serialization and the
runtime of local facet-neighbor operations remain separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A base coordinate is bounded by the total barycentric mass. -/
theorem kuhnCell_base_le {d q : ℕ} (c : Cell d q)
    (i : Fin (d + 1)) : c.base i ≤ q := by
  have hle : c.base i ≤ ∑ j, c.base j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa [c.sum_base] using hle

/-- Binary width of one base coordinate. -/
theorem kuhnCell_base_size_le {d q : ℕ} (c : Cell d q)
    (i : Fin (d + 1)) : Nat.size (c.base i) ≤ Nat.size q :=
  Nat.size_le_size (kuhnCell_base_le c i)

/-- Binary width of one permutation value. -/
theorem kuhnCell_perm_size_le {d q : ℕ} (c : Cell d q)
    (i : Fin d) : Nat.size (c.perm i).val ≤ Nat.size d := by
  apply Nat.size_le_size
  exact Nat.le_of_lt (c.perm i).isLt

/-- A simple payload bound for the base and permutation lists. -/
def kuhnCellCoordinateBitBound (d q : ℕ) : ℕ :=
  (d + 1) * Nat.size q + d * Nat.size d

/-- The coordinate payload of a Kuhn cell has polynomial binary length. -/
theorem kuhnCell_total_coord_size_le {d q : ℕ} (c : Cell d q) :
    (∑ i : Fin (d + 1), Nat.size (c.base i)) +
      (∑ j : Fin d, Nat.size (c.perm j).val) ≤
      kuhnCellCoordinateBitBound d q := by
  have hbase : (∑ i : Fin (d + 1), Nat.size (c.base i)) ≤
      (d + 1) * Nat.size q := by
    calc
      _ ≤ ∑ _i : Fin (d + 1), Nat.size q := by
        apply Finset.sum_le_sum
        intro i _
        exact kuhnCell_base_size_le c i
      _ = _ := by simp
  have hperm : (∑ j : Fin d, Nat.size (c.perm j).val) ≤
      d * Nat.size d := by
    calc
      _ ≤ ∑ _j : Fin d, Nat.size d := by
        apply Finset.sum_le_sum
        intro j _
        exact kuhnCell_perm_size_le c j
      _ = _ := by simp
  unfold kuhnCellCoordinateBitBound
  omega

end FairDivision.FE
