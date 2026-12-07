import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropComputable

/-!
# Finite zero-facet test for a downward Kuhn neighbor

The downward candidate can be determined from the upper cell alone: all
vertices of its zero facet must lie on the old face. This is a finite test
over vertex indices. On success, the computable face-drop decoder supplies
the unique lower cell. The finite Boolean test and optional decoder compile; the dependent
local-candidate enumeration is checked separately.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Finite-index form of the old-face zero-facet condition. -/
def kuhnZeroFacetOnOldFace {d q : ℕ} (c : Cell (d + 2) q) : Prop :=
  ∀ k : Fin (d + 2), (c.vertex k.succ).1 (Fin.last (d + 2)) = 0

/-- The finite vertex test implies the old-face condition required by the
proved face-drop decoder. -/
theorem kuhnZeroFacetOnOldFace.to_face {d q : ℕ}
    (c : Cell (d + 2) q) (h : kuhnZeroFacetOnOldFace c) :
    ∀ v ∈ facetVerts c 0, v.1 (Fin.last (d + 2)) = 0 := by
  intro v hv
  rw [kuhnFacetVerts_eq_image_succAbove] at hv
  simp only [Fin.succAbove_zero] at hv
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
  exact h k

/-- Boolean finite-index test of the old-face condition. -/
def kuhnZeroFacetOnOldFaceBool {d q : ℕ} (c : Cell (d + 2) q) : Bool :=
  (List.finRange (d + 2)).all fun k =>
    decide ((c.vertex k.succ).1 (Fin.last (d + 2)) = 0)

/-- The Boolean test is exact. -/
theorem kuhnZeroFacetOnOldFaceBool_eq_true_iff {d q : ℕ}
    (c : Cell (d + 2) q) :
    kuhnZeroFacetOnOldFaceBool c = true ↔ kuhnZeroFacetOnOldFace c := by
  simp only [kuhnZeroFacetOnOldFaceBool, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, kuhnZeroFacetOnOldFace,
    forall_const]

/-- A computable optional downward decoder. The failed finite test returns
`none`; a successful test returns the unique lower cell. -/
def kuhnFaceDrop? {d q : ℕ}
    (c : Cell (d + 2) q) : Option (Cell (d + 1) q) :=
  if h : kuhnZeroFacetOnOldFaceBool c = true then
    some (kuhnFaceDropCellComputable c
      (kuhnZeroFacetOnOldFace.to_face c
        ((kuhnZeroFacetOnOldFaceBool_eq_true_iff c).mp h)))
  else none

/-- Every canonical lift passes the finite face test and decodes to its
original lower cell. -/
theorem kuhnFaceDrop?_lift {d q : ℕ}
    (c : Cell (d + 1) q) :
    kuhnFaceDrop? (kuhnFaceLiftCell c) = some c := by
  have h : kuhnZeroFacetOnOldFace (kuhnFaceLiftCell c) := by
    intro k
    exact kuhnFaceLiftCell_zeroFacetOnFace c _ (by
      rw [kuhnFaceLiftCell_facet_zero]
      apply Finset.mem_image.mpr
      exact ⟨c.vertex k, by
        change c.vertex k ∈ Finset.univ.image c.vertex
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, by
        rw [kuhnFaceLiftCell_vertex_succ]⟩)
  have hb : kuhnZeroFacetOnOldFaceBool (kuhnFaceLiftCell c) = true :=
    (kuhnZeroFacetOnOldFaceBool_eq_true_iff _).mpr h
  simp only [kuhnFaceDrop?, dif_pos hb]
  exact congrArg some (kuhnFaceDropCellComputable_lift c)

end FairDivision.FE
