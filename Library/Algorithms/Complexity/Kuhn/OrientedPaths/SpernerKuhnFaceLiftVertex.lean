import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftCell

/-!
# Vertices of the nested-face Kuhn-cell lift

After the new first vertex, every vertex of the lifted cell is the
zero-extended corresponding vertex of the lower-dimensional cell.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

theorem kuhnFaceLiftCell_vertex_succ {d q : ℕ}
    (c : Cell (d + 1) q) (k : Fin (d + 2)) :
    (kuhnFaceLiftCell c).vertex k.succ = kuhnFaceEmbed (c.vertex k) := by
  apply Pt.ext
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · have hhi := (kuhnFaceLiftCell c).vertex_val k.succ j.castSucc
    have hlo := c.vertex_val k j
    change (((kuhnFaceLiftCell c).vertex k.succ).1 j.castSucc : ℤ) =
      (kuhnFaceLiftBase c j.castSucc : ℤ) +
        voff (kuhnFaceLiftPerm c.perm) k.succ j.castSucc at hhi
    rw [kuhnFaceLiftOffset_castSucc] at hhi
    have hbase := kuhnFaceLiftBase_first_offset c j.castSucc
    simp only [Fin.snoc_castSucc] at hbase
    simp only [kuhnFaceEmbed_castSucc]
    exact_mod_cast (by omega :
      ((((kuhnFaceLiftCell c).vertex k.succ).1 j.castSucc : ℕ) : ℤ) =
        (((c.vertex k).1 j : ℕ) : ℤ))
  · have hhi := (kuhnFaceLiftCell c).vertex_val k.succ (Fin.last (d + 2))
    change (((kuhnFaceLiftCell c).vertex k.succ).1 (Fin.last (d + 2)) : ℤ) =
      (kuhnFaceLiftBase c (Fin.last (d + 2)) : ℤ) +
        voff (kuhnFaceLiftPerm c.perm) k.succ (Fin.last (d + 2)) at hhi
    rw [kuhnFaceLiftOffset_last] at hhi
    simp only [kuhnFaceLiftBase_last, Nat.cast_one] at hhi
    simp only [kuhnFaceEmbed_last]
    omega

end FairDivision.FE
