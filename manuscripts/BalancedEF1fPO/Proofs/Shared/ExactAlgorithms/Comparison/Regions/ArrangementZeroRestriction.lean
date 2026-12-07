import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ArrangementZeroSlice
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ArrangementSignPatterns

/-!
# Restricting an affine arrangement to one zero hyperplane

The old sign patterns that occur on a new comparison's zero hyperplane are
precisely the sign patterns of the old forms on the kernel parameter space.
The restricted search region remains convex.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- An affine zero-slice arrangement, represented on the kernel of the
linear part of the new form. -/
def restrictedAffineForms
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (old : Fin k → V →ᵃ[ℝ] ℝ)
    (new : V →ᵃ[ℝ] ℝ) (x₀ : V) :
    Fin k → (LinearMap.ker new.linear) →ᵃ[ℝ] ℝ :=
  fun i => (old i).comp (affineZeroSliceParam new x₀)

/-- Exact identification of the zero faces with the smaller-dimensional
restricted arrangement. -/
theorem affineZeroPatterns_eq_restricted
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Set V) {k : ℕ} (old : Fin k → V →ᵃ[ℝ] ℝ)
    (new : V →ᵃ[ℝ] ℝ) (x₀ : V) (hx₀ : new x₀ = 0) :
    affineZeroPatterns C old new =
      affineSignPatterns ((affineZeroSliceParam new x₀) ⁻¹' C)
        (restrictedAffineForms old new x₀) := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨x, hxC, hxold, hxnew⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨u, hu⟩ :=
      affineZeroSliceParam_surj_zero new x₀ hx₀ x hxnew
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, u, ?_, ?_⟩
    · change affineZeroSliceParam new x₀ u ∈ C
      rw [hu]
      exact hxC
    · intro i
      simpa [restrictedAffineForms, hu] using hxold i
  · intro hs
    obtain ⟨u, huC, huold⟩ := (Finset.mem_filter.mp hs).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, affineZeroSliceParam new x₀ u,
      huC, ?_, affineZeroSliceParam_eq_zero new x₀ hx₀ u⟩
    intro i
    simpa [restrictedAffineForms] using huold i

/-- The search region on the restricted hyperplane remains convex. -/
theorem convex_affineZeroSlice_preimage
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Set V) (hC : Convex ℝ C)
    (new : V →ᵃ[ℝ] ℝ) (x₀ : V) :
    Convex ℝ ((affineZeroSliceParam new x₀) ⁻¹' C) :=
  hC.affine_preimage (affineZeroSliceParam new x₀)

end FairDivision.FE
