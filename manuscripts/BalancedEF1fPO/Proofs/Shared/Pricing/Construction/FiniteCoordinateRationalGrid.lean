import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalGridPerturbation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Rational perturbation for any finite coordinate type

The FE valuation coordinates are agent–item pairs. This transports the
compiled `Fin`-indexed grid theorem across Mathlib's canonical finite-index
equivalence, preserving exact coordinate degrees and evaluations.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A finite family of nonzero rational polynomials admits a nearby rational
valuation table on any finite coordinate type. If each polynomial has degree
at most `d` in each coordinate, the coordinate grid length is
`d * I.card + 1`. -/
theorem exists_nearby_rational_polynomial_perturbation_fintype
    {σ ι : Type*} [Fintype σ] (I : Finset ι)
    (P : ι → MvPolynomial σ ℚ)
    (hP : ∀ j ∈ I, P j ≠ 0)
    (v : σ → ℚ) (η : ℚ) (hη : 0 < η)
    (d : ℕ)
    (hdeg : ∀ j ∈ I, ∀ x : σ, (P j).degreeOf x ≤ d) :
    ∃ w : σ → ℚ,
      (∀ x, |w x - v x| ≤ η) ∧
      ∀ j ∈ I, MvPolynomial.eval w (P j) ≠ 0 := by
  classical
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let P' : ι → MvPolynomial (Fin (Fintype.card σ)) ℚ :=
    fun j => MvPolynomial.rename e (P j)
  have hP' : ∀ j ∈ I, P' j ≠ 0 := by
    intro j hj
    change MvPolynomial.rename e (P j) ≠ 0
    exact (MvPolynomial.rename_eq_zero_iff_of_injective (P j) e.injective).not.mpr
      (hP j hj)
  have hdeg' : ∀ j ∈ I, ∀ k, (P' j).degreeOf k ≤ d := by
    intro j hj k
    let x : σ := e.symm k
    have hk : e x = k := e.apply_symm_apply k
    rw [← hk]
    change (MvPolynomial.rename e (P j)).degreeOf (e x) ≤ d
    rw [MvPolynomial.degreeOf_rename_of_injective e.injective]
    exact hdeg j hj x
  obtain ⟨w', hnear, hnonzero⟩ :=
    exists_nearby_rational_polynomial_perturbation
      I P' hP' (fun k => v (e.symm k)) η hη d hdeg'
  refine ⟨fun x => w' (e x), ?_, ?_⟩
  · intro x
    simpa only [e.symm_apply_apply] using hnear (e x)
  · intro j hj
    have hz := hnonzero j hj
    simpa only [P', MvPolynomial.eval_rename, Function.comp_def,
      e.symm_apply_apply] using hz

end FairDivision.FE
