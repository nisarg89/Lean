import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Algebraic independence of generic FE valuations

The manuscript's few-ties argument first treats all valuation entries as
independent indeterminates over the rational numbers. Their images in the
fraction field of the multivariate polynomial ring remain algebraically
independent, as do the entries selected by any tied-pair set.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Rational-function field in the valuation coordinates. -/
abbrev GenericValuationField (σ : Type*) :=
  FractionRing (MvPolynomial σ ℚ)

/-- One independent valuation coordinate viewed in the fraction field. -/
noncomputable def genericValuation {σ : Type*} (x : σ) :
    GenericValuationField σ :=
  algebraMap (MvPolynomial σ ℚ) (GenericValuationField σ)
    (MvPolynomial.X x)

/-- The full generic valuation family remains algebraically independent
after passing from polynomials to rational functions. -/
theorem genericValuation_algebraicIndependent (σ : Type*) :
    AlgebraicIndependent ℚ (genericValuation (σ := σ)) := by
  let f : MvPolynomial σ ℚ →ₐ[ℚ] GenericValuationField σ :=
    (Algebra.ofId (MvPolynomial σ ℚ) (GenericValuationField σ)).restrictScalars ℚ
  have hf : Function.Injective f :=
    IsFractionRing.injective (MvPolynomial σ ℚ) (GenericValuationField σ)
  have h := (MvPolynomial.algebraicIndependent_X σ ℚ).map' hf
  have heq : (f ∘ (MvPolynomial.X : σ → MvPolynomial σ ℚ)) =
      genericValuation (σ := σ) := by
    funext x
    rfl
  rw [heq] at h
  exact h

/-- Restricting to an arbitrary set of agent–item pairs preserves
algebraic independence. -/
theorem genericValuation_on_subset_algebraicIndependent
    {σ : Type*} (E : Set σ) :
    AlgebraicIndependent ℚ
      (fun x : E => genericValuation (σ := σ) x.1) := by
  simpa only [Function.comp_def] using
    (genericValuation_algebraicIndependent σ).comp
      (fun x : E => x.1) Subtype.val_injective

end FairDivision.FE
