import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ArrangementPatternConvex
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Parameterizing an affine zero slice

For a nonconstant affine comparison, its zero hyperplane is a translate of
the kernel of its linear part. The kernel has one smaller finite dimension.
This is the geometric restriction step in the all-face arrangement count.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Parameterization of the zero slice of `f` around a chosen zero `x₀`.
Its domain is the kernel of the linear part. -/
def affineZeroSliceParam {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ᵃ[ℝ] ℝ) (x₀ : V) :
    (LinearMap.ker f.linear) →ᵃ[ℝ] V where
  toFun u := (u : V) + x₀
  linear := (LinearMap.ker f.linear).subtype
  map_vadd' := by
    intro p v
    change (((v + p : LinearMap.ker f.linear) : V) + x₀) =
      (v : V) + ((p : V) + x₀)
    simp [add_assoc]

/-- Every parameter of the kernel gives a point on the zero slice. -/
theorem affineZeroSliceParam_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ᵃ[ℝ] ℝ) (x₀ : V) (hx₀ : f x₀ = 0)
    (u : LinearMap.ker f.linear) :
    f (affineZeroSliceParam f x₀ u) = 0 := by
  change f ((u : V) + x₀) = 0
  rw [show (u : V) + x₀ = (u : V) +ᵥ x₀ by rfl, f.map_vadd]
  simpa [vadd_eq_add, hx₀] using u.property

/-- Conversely, every point on the zero slice occurs in the kernel
parameterization. -/
theorem affineZeroSliceParam_surj_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ᵃ[ℝ] ℝ) (x₀ : V) (hx₀ : f x₀ = 0)
    (x : V) (hx : f x = 0) :
    ∃ u : LinearMap.ker f.linear,
      affineZeroSliceParam f x₀ u = x := by
  have hker : x - x₀ ∈ LinearMap.ker f.linear := by
    rw [LinearMap.mem_ker]
    simpa [vsub_eq_sub, hx, hx₀] using f.linear_apply_vsub x x₀
  refine ⟨⟨x - x₀, hker⟩, ?_⟩
  change (x - x₀) + x₀ = x
  abel

/-- A nonconstant scalar affine map has a zero-slice parameter space of
one smaller real dimension. -/
theorem finrank_affineZeroSliceParam_add_one
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (f : V →ᵃ[ℝ] ℝ) (hlin : f.linear ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f.linear) + 1 =
      Module.finrank ℝ V := by
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hlin

end FairDivision.FE
