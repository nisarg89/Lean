import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftPerm

/-!
# The base vector for a one-dimension Kuhn-face lift

Move one unit from the lower simplex's final coordinate to the new final
coordinate. Combined with the prepended final simple root, the first
vertex after that root is exactly the lower cell's base point embedded
in the higher-dimensional face.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Candidate base of the higher-dimensional cell whose zero facet is a
lower-dimensional Kuhn cell. -/
def kuhnFaceLiftBase {d q : ℕ}
    (c : Cell (d + 1) q) : Fin (d + 3) → ℕ :=
  Fin.snoc
    (fun i : Fin (d + 2) =>
      if i = Fin.last (d + 1)
      then c.base i - 1
      else c.base i)
    1

@[simp] theorem kuhnFaceLiftBase_last {d q : ℕ}
    (c : Cell (d + 1) q) :
    kuhnFaceLiftBase c (Fin.last (d + 2)) = 1 := by
  simp [kuhnFaceLiftBase]

@[simp] theorem kuhnFaceLiftBase_castSucc {d q : ℕ}
    (c : Cell (d + 1) q) (i : Fin (d + 2)) :
    kuhnFaceLiftBase c i.castSucc =
      if i = Fin.last (d + 1) then c.base i - 1 else c.base i := by
  simp [kuhnFaceLiftBase]

/-- The base shift preserves the total barycentric mass. -/
theorem kuhnFaceLiftBase_sum {d q : ℕ}
    (c : Cell (d + 1) q) :
    ∑ i, kuhnFaceLiftBase c i = q := by
  have hpos := kuhnCell_base_last_pos c
  have hsum := c.sum_base
  rw [Fin.sum_univ_castSucc] at hsum
  calc
    ∑ i, kuhnFaceLiftBase c i =
      (∑ i : Fin (d + 2),
        (if i = Fin.last (d + 1)
         then c.base i - 1 else c.base i)) + 1 := by
        rw [Fin.sum_univ_castSucc]
        simp
    _ = (∑ i : Fin (d + 1), c.base i.castSucc) +
        (c.base (Fin.last (d + 1)) - 1) + 1 := by
        rw [Fin.sum_univ_castSucc]
        simp
    _ = q := by omega

end FairDivision.FE
