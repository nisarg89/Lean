import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropFields
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropLift
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnBoundaryDescendUnique

/-!
# Explicit finite decoder for the lower boundary-face permutation

Mathlib's `decomposeFin'` is noncomputable because it obtains an inverse by
finite bijectivity. On the relevant zero facet, the first upper root is the
last simple root. The remaining forward fields are the upper tail with that
last root removed, and the inverse fields follow from the upper permutation's
stored inverse. This module stages a computable permutation, then a lower
cell whose data fields do not use the abstract decomposition.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The explicit inverse-tail index exists because the upper first root is
last whereas every cast-successor index lies strictly below last. -/
private theorem kuhnFaceDrop_inverse_tail_ne_zero {d q : ℕ}
    (c : Cell (d + 2) q)
    (hfirst : c.perm 0 = Fin.last (d + 1))
    (i : Fin (d + 1)) : c.perm.symm i.castSucc ≠ 0 := by
  intro hzero
  have heq : i.castSucc = Fin.last (d + 1) := by
    calc
      i.castSucc = c.perm (c.perm.symm i.castSucc) :=
        (c.perm.apply_symm_apply i.castSucc).symm
      _ = c.perm 0 := congrArg c.perm hzero
      _ = Fin.last (d + 1) := hfirst
  exact Fin.castSucc_ne_last i heq

/-- The tail of a boundary upper-cell permutation, with an explicit stored
inverse. Unlike Mathlib's generic `decomposeFin'`, its data are computable. -/
def kuhnFaceDropPermComputable {d q : ℕ}
    (c : Cell (d + 2) q)
    (hfirst : c.perm 0 = Fin.last (d + 1)) :
    Equiv.Perm (Fin (d + 1)) where
  toFun j := (c.perm j.succ).castPred
    (kuhnFaceDropPerm_tail_ne_last c hfirst j)
  invFun i := (c.perm.symm i.castSucc).pred
    (kuhnFaceDrop_inverse_tail_ne_zero c hfirst i)
  left_inv := by
    intro j
    apply Fin.succ_injective
    calc
      ((c.perm.symm
        ((c.perm j.succ).castPred
          (kuhnFaceDropPerm_tail_ne_last c hfirst j)).castSucc).pred
          (kuhnFaceDrop_inverse_tail_ne_zero c hfirst
            ((c.perm j.succ).castPred
              (kuhnFaceDropPerm_tail_ne_last c hfirst j)))).succ =
          c.perm.symm
            ((c.perm j.succ).castPred
              (kuhnFaceDropPerm_tail_ne_last c hfirst j)).castSucc :=
                Fin.succ_pred _ _
      _ = c.perm.symm (c.perm j.succ) := by
            rw [Fin.castSucc_castPred]
      _ = j.succ := c.perm.symm_apply_apply _
  right_inv := by
    intro i
    apply Fin.castSucc_injective
    calc
      ((c.perm
        ((c.perm.symm i.castSucc).pred
          (kuhnFaceDrop_inverse_tail_ne_zero c hfirst i)).succ).castPred
          (kuhnFaceDropPerm_tail_ne_last c hfirst
            ((c.perm.symm i.castSucc).pred
              (kuhnFaceDrop_inverse_tail_ne_zero c hfirst i)))).castSucc =
          c.perm
            ((c.perm.symm i.castSucc).pred
              (kuhnFaceDrop_inverse_tail_ne_zero c hfirst i)).succ :=
                Fin.castSucc_castPred _ _
      _ = c.perm (c.perm.symm i.castSucc) := by
            rw [Fin.succ_pred]
      _ = i.castSucc := c.perm.apply_symm_apply _

/-- The explicit permutation has exactly the old abstract lower tail fields. -/
theorem kuhnFaceDropPermComputable_eq {d q : ℕ}
    (c : Cell (d + 2) q)
    (hfirst : c.perm 0 = Fin.last (d + 1)) :
    kuhnFaceDropPermComputable c hfirst = kuhnFaceDropPerm c := by
  apply Equiv.ext
  intro j
  change (c.perm j.succ).castPred
    (kuhnFaceDropPerm_tail_ne_last c hfirst j) =
      (kuhnFaceDropPerm c) j
  exact (kuhnFaceDropPerm_field_eq c hfirst j).symm

/-- Boundary-face cell with explicit, computable data fields. The validity
proof may reuse the old mathematical cell, but the erased proof does not
supply or alter the output data. -/
def kuhnFaceDropCellComputable {d q : ℕ}
    (c : Cell (d + 2) q)
    (hface : ∀ v ∈ facetVerts c 0,
      v.1 (Fin.last (d + 2)) = 0) : Cell (d + 1) q where
  base := kuhnFaceDropBase c
  perm := kuhnFaceDropPermComputable c
    (kuhnBoundaryZeroFacet_first_root_last c hface)
  sum_base := kuhnFaceDropBase_sum c hface
  valid := by
    have hperm := kuhnFaceDropPermComputable_eq c
      (kuhnBoundaryZeroFacet_first_root_last c hface)
    simpa only [hperm, kuhnFaceDropCell] using
      (kuhnFaceDropCell c hface).valid

/-- The new data decoder agrees with the previously proved boundary face. -/
theorem kuhnFaceDropCellComputable_eq {d q : ℕ}
    (c : Cell (d + 2) q)
    (hface : ∀ v ∈ facetVerts c 0,
      v.1 (Fin.last (d + 2)) = 0) :
    kuhnFaceDropCellComputable c hface = kuhnFaceDropCell c hface := by
  have hperm := kuhnFaceDropPermComputable_eq c
    (kuhnBoundaryZeroFacet_first_root_last c hface)
  simp only [kuhnFaceDropCellComputable, kuhnFaceDropCell, hperm]

/-- The zero facet of a canonical lift is a genuine old-face facet. -/
theorem kuhnFaceLiftCell_zeroFacetOnFace {d q : ℕ}
    (c : Cell (d + 1) q) :
    ∀ v ∈ facetVerts (kuhnFaceLiftCell c) 0,
      v.1 (Fin.last (d + 2)) = 0 := by
  intro v hv
  rw [kuhnFaceLiftCell_facet_zero] at hv
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
  exact kuhnFaceEmbed_last p

/-- Decoding the canonical lift returns its original lower cell. -/
theorem kuhnFaceDropCellComputable_lift {d q : ℕ}
    (c : Cell (d + 1) q) :
    kuhnFaceDropCellComputable (kuhnFaceLiftCell c)
      (kuhnFaceLiftCell_zeroFacetOnFace c) = c := by
  apply kuhnFaceLiftCell_injective
  rw [kuhnFaceDropCellComputable_eq]
  exact kuhnFaceDropCell_lift_eq
    (kuhnFaceLiftCell c) (kuhnFaceLiftCell_zeroFacetOnFace c)

end FairDivision.FE
