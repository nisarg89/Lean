import FairDivision.Computation.Topology.FiniteCubeBrouwer

/-!
# Fixed points on a finite nonnegative price box

The bounded price space in the Echenique–Miralles–Zhang pseudo-market proof is
an equal-sided nonnegative box. Scaling by a positive price ceiling identifies
it with the unit cube; the Brouwer statement is then inherited from the
neutral simplex/cube geometry.
-/

set_option autoImplicit false

open scoped Topology

namespace FairDivision.Topology

/-- The finite-dimensional nonnegative price box with a common ceiling. -/
def finitePriceBox (n : ℕ) (cap : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) cap)

/-- Positive scaling identifies the unit cube with a price box. -/
noncomputable def finiteUnitCubePriceBoxHomeomorph (n : ℕ)
    (cap : ℝ) (hcap : 0 < cap) :
    finiteUnitCube n ≃ₜ finitePriceBox n cap where
  toFun x := ⟨fun i => cap * x.1 i, by
    intro i _
    have hi := x.2 i (Set.mem_univ i)
    exact ⟨mul_nonneg hcap.le hi.1, by nlinarith [hi.2]⟩⟩
  invFun x := ⟨fun i => x.1 i / cap, by
    intro i _
    have hi := x.2 i (Set.mem_univ i)
    exact ⟨div_nonneg hi.1 hcap.le, (div_le_one hcap).2 hi.2⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change (cap * x.1 i) / cap = x.1 i
    field_simp [ne_of_gt hcap]
  right_inv x := by
    apply Subtype.ext
    funext i
    change cap * (x.1 i / cap) = x.1 i
    field_simp [ne_of_gt hcap]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_subtype_val).div_const _

/-- Every continuous self-map of a nonnegative finite price box has a fixed
point. -/
theorem finitePriceBox_fixedPoint (n : ℕ) (cap : ℝ) (hcap : 0 < cap)
    (f : finitePriceBox n cap → finitePriceBox n cap) (hf : Continuous f) :
    ∃ x : finitePriceBox n cap, f x = x := by
  let e := finiteUnitCubePriceBoxHomeomorph n cap hcap
  let g : finiteUnitCube n → finiteUnitCube n := fun y => e.symm (f (e y))
  have hg : Continuous g := e.symm.continuous.comp (hf.comp e.continuous)
  obtain ⟨y, hy⟩ := finiteUnitCube_fixedPoint n g hg
  refine ⟨e y, ?_⟩
  have h := congrArg e hy
  simpa [g] using h

end FairDivision.Topology
