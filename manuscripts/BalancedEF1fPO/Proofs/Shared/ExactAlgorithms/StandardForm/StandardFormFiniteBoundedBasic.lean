import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBoundedBasic
import Mathlib.Data.Fintype.EquivFin

/-!
# Bounded basic solutions with arbitrary finite row and column indices

The compiled standard-form theorem uses `Fin` indices. This adapter reindexes a
finite system, including its objective and kernel-form basicness, without a new
optimization argument. It is a mathematical existence result; it does not
assert a running-time bound for finding the basic point.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Standard-form feasibility with arbitrary finite index types. -/
def FiniteStandardFeasible {I J : Type*} [Fintype J]
    (A : Matrix I J ℚ) (b : I → ℚ) (x : J → ℚ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ A.mulVec x = b

/-- The objective of a finite-index standard-form program. -/
def finiteStandardObjective {J : Type*} [Fintype J]
    (cost x : J → ℚ) : ℚ :=
  ∑ j, cost j * x j

/-- Kernel form of independence of the columns used by a finite-index
standard-form point. -/
def IsBasicFiniteStandardSolution {I J : Type*} [Fintype J]
    (A : Matrix I J ℚ) (x : J → ℚ) : Prop :=
  ∀ d : J → ℚ, A.mulVec d = 0 →
    (∀ j, x j = 0 → d j = 0) → d = 0

/-- A bounded finite-index rational standard-form system has a basic feasible
point whose objective is at least that of any supplied feasible point. -/
theorem exists_basic_finite_standard_solution_objective_ge_of_bounded
    {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℚ) (b : I → ℚ)
    (cost y : J → ℚ)
    (hy : FiniteStandardFeasible A b y)
    (B : ℚ)
    (hbounded : ∀ z : J → ℚ,
      FiniteStandardFeasible A b z → ∀ j, z j ≤ B) :
    ∃ x : J → ℚ,
      FiniteStandardFeasible A b x ∧
      IsBasicFiniteStandardSolution A x ∧
      finiteStandardObjective cost y ≤ finiteStandardObjective cost x := by
  classical
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let eJ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let Af : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card J)) ℚ :=
    A.submatrix eI eJ
  let bf : Fin (Fintype.card I) → ℚ := b ∘ eI
  let cf : Fin (Fintype.card J) → ℚ := cost ∘ eJ
  let yf : Fin (Fintype.card J) → ℚ := y ∘ eJ
  have hreindex (z : Fin (Fintype.card J) → ℚ) :
      Af.mulVec z = (A.mulVec (z ∘ eJ.symm)) ∘ eI := by
    exact Matrix.submatrix_mulVec_equiv A z eI eJ
  have hyf : StandardFeasible Af bf yf := by
    refine ⟨fun j => hy.1 (eJ j), ?_⟩
    rw [hreindex]
    have hcomp : yf ∘ eJ.symm = y := by
      funext j
      simp [yf]
    rw [hcomp]
    funext i
    exact congrFun hy.2 (eI i)
  have hboundf : ∀ z : Fin (Fintype.card J) → ℚ,
      StandardFeasible Af bf z → ∀ j, z j ≤ B := by
    intro z hz j
    let zJ : J → ℚ := z ∘ eJ.symm
    have hzJ : FiniteStandardFeasible A b zJ := by
      refine ⟨?_, ?_⟩
      · intro k
        simpa [zJ] using hz.1 (eJ.symm k)
      · have h := hz.2
        rw [hreindex] at h
        funext k
        have hk := congrFun h (eI.symm k)
        simpa [bf, zJ] using hk
    have hj := hbounded zJ hzJ (eJ j)
    simpa [zJ] using hj
  obtain ⟨xf, hxf, hbasicf, hobjf⟩ :=
    exists_basic_standard_solution_objective_ge_of_bounded
      Af bf cf yf hyf B hboundf
  let x : J → ℚ := xf ∘ eJ.symm
  refine ⟨x, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro j
      simpa [x] using hxf.1 (eJ.symm j)
    · have h := hxf.2
      rw [hreindex] at h
      funext i
      have hi := congrFun h (eI.symm i)
      simpa [bf, x] using hi
  · intro d hd hsupp
    let df : Fin (Fintype.card J) → ℚ := d ∘ eJ
    have hdf : Af.mulVec df = 0 := by
      rw [hreindex]
      have hcomp : df ∘ eJ.symm = d := by
        funext j
        simp [df]
      rw [hcomp]
      funext i
      exact congrFun hd (eI i)
    have hsuppf : ∀ j, xf j = 0 → df j = 0 := by
      intro j hj
      have hj' : x (eJ j) = 0 := by simpa [x] using hj
      exact hsupp (eJ j) hj'
    have hzero := hbasicf df hdf hsuppf
    funext j
    have hj := congrFun hzero (eJ.symm j)
    simpa [df] using hj
  · have hyobj : standardObjective cf yf =
        finiteStandardObjective cost y := by
      change (∑ j : Fin (Fintype.card J),
        cost (eJ j) * y (eJ j)) = ∑ j : J, cost j * y j
      exact eJ.sum_comp (fun j => cost j * y j)
    have hxobj : standardObjective cf xf =
        finiteStandardObjective cost x := by
      change (∑ j : Fin (Fintype.card J),
        cost (eJ j) * xf j) = ∑ j : J, cost j * xf (eJ.symm j)
      simpa only [eJ.symm_apply_apply] using
        (eJ.sum_comp (fun j => cost j * xf (eJ.symm j)))
    simpa only [hyobj, hxobj] using hobjf

end FairDivision.FE
