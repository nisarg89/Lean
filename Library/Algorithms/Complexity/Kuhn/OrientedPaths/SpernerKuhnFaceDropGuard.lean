import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropOptionConverse
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnBoundaryShift
import Mathlib.Tactic

/-!
# Two literal field comparisons for the downward face test

For a valid Kuhn cell, its final barycentric coordinate is nonincreasing
along the vertex order. Thus the zero facet lies on the old face exactly
when the first retained vertex has final coordinate zero. The cell's final
base coordinate is positive, so this is precisely the base-one and
first-root-last pair of comparisons used by the physical producer.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnFaceDropGuard

open FairDivision.FE CRNT.Analysis.SpernerN

/-- One retained zero coordinate forces all retained zero coordinates. -/
theorem on_old_face_iff_first {d q : ℕ} (c : Cell (d + 2) q) :
    kuhnZeroFacetOnOldFace c ↔ (c.vertex 1).1 (Fin.last (d + 2)) = 0 := by
  constructor
  · intro h
    simpa using h (0 : Fin (d + 2))
  · intro h k
    have hle := kuhnVertex_last_antitone c 1 k.succ (by simp)
    change (c.vertex k.succ).1 (Fin.last (d + 2)) ≤
      (c.vertex 1).1 (Fin.last (d + 2)) at hle
    omega

/-- The exact scalar guard used by the lower-neighbor program. -/
def Guard {d q : ℕ} (c : Cell (d + 2) q) : Prop :=
  c.base (Fin.last (d + 2)) = 1 ∧ c.perm 0 = Fin.last (d + 1)

instance {d q : ℕ} (c : Cell (d + 2) q) : Decidable (Guard c) := by
  unfold Guard
  infer_instance

theorem on_old_face_iff_guard {d q : ℕ} (c : Cell (d + 2) q) :
    kuhnZeroFacetOnOldFace c ↔ Guard c := by
  rw [on_old_face_iff_first]
  constructor
  · intro hfirst
    have hface := kuhnZeroFacetOnOldFace.to_face c ((on_old_face_iff_first c).mpr hfirst)
    have hroot := kuhnBoundaryZeroFacet_first_root_last c hface
    have hval := c.vertex_val 1 (Fin.last (d + 2))
    rw [voff_one,hroot,root] at hval
    have hne : (Fin.last (d + 2) : Fin (d + 3)) ≠ (Fin.last (d + 1)).castSucc := by
      exact (Fin.castSucc_ne_last (Fin.last (d + 1))).symm
    simp [hfirst,hne] at hval
    exact ⟨by omega,hroot⟩
  · rintro ⟨hbase,hroot⟩
    have hval := c.vertex_val 1 (Fin.last (d + 2))
    rw [voff_one,hroot,root] at hval
    have hne : (Fin.last (d + 2) : Fin (d + 3)) ≠ (Fin.last (d + 1)).castSucc :=
      (Fin.castSucc_ne_last (Fin.last (d + 1))).symm
    simp [hbase,hne] at hval
    omega

/-- The finite test's success bit is exactly the two field comparisons. -/
theorem option_success_iff {d q : ℕ} (c : Cell (d + 2) q) :
    (kuhnFaceDrop? c).isSome = true ↔ Guard c := by
  unfold kuhnFaceDrop?
  by_cases hb : kuhnZeroFacetOnOldFaceBool c = true
  · have hg := (on_old_face_iff_guard c).mp ((kuhnZeroFacetOnOldFaceBool_eq_true_iff c).mp hb)
    simp [hb,hg]
  · have hg : ¬ Guard c := by
      intro hg
      exact hb ((kuhnZeroFacetOnOldFaceBool_eq_true_iff c).mpr ((on_old_face_iff_guard c).mpr hg))
    simp [hb,hg]

/-- The same literal fields construct the previously certified lower cell. -/
def lower {d q : ℕ} (c : Cell (d + 2) q) (h : Guard c) : Cell (d + 1) q :=
  kuhnFaceDropCellComputable c
    (kuhnZeroFacetOnOldFace.to_face c ((on_old_face_iff_guard c).mpr h))

theorem option_of_guard {d q : ℕ} (c : Cell (d + 2) q) (h : Guard c) :
    kuhnFaceDrop? c = some (lower c h) := by
  have hb := (kuhnZeroFacetOnOldFaceBool_eq_true_iff c).mpr ((on_old_face_iff_guard c).mpr h)
  simp [kuhnFaceDrop?,hb,lower]

/-- Lower coordinates are copied except for restoring one unit to their
final retained coordinate. -/
theorem lower_base {d q : ℕ} (c : Cell (d + 2) q) (h : Guard c) (i : Fin (d + 2)) :
    (lower c h).base i = c.base i.castSucc + (if i.val = d + 1 then 1 else 0) := by
  change (c.vertex 1).1 i.castSucc = _
  have hv := c.vertex_val 1 i.castSucc
  rw [voff_one,h.2,root] at hv
  have hne : i.castSucc ≠ (Fin.last (d + 1)).succ := by
    apply Fin.ne_of_val_ne
    simp only [Fin.val_castSucc,Fin.val_succ,Fin.val_last]
    have := i.isLt
    omega
  simp only [if_neg hne,sub_zero,Fin.ext_iff,Fin.val_castSucc,Fin.val_last] at hv
  simp only [Fin.val_succ, Fin.val_last, Fin.val_castSucc] at hv
  split_ifs at * <;> omega

/-- Each actual lower forward root is the next actual upper forward root. -/
theorem lower_perm {d q : ℕ} (c : Cell (d + 2) q) (h : Guard c) (i : Fin (d + 1)) :
    ((lower c h).perm i).val = (c.perm i.succ).val := by
  rfl

end FairDivision.FE.SpernerKuhnFaceDropGuard
