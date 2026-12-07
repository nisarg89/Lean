import EconCSLib.Math.LinearAlgebra.FourierMotzkin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic

/-! A finite-variable-index wrapper for the theorem of alternatives. -/

set_option autoImplicit false

namespace FairDivision.Optimization

open EconCSLib.LinearAlgebra

/-- Feasibility of a finite weak linear system with arbitrary finite variable
indices. -/
def FiniteIsFeasible {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (b : I → ℝ) : Prop :=
  ∃ x : J → ℝ, ∀ i, b i ≤ ∑ j : J, A i j * x j

/-- A nonnegative Farkas certificate for the same finite system. -/
def FiniteIsCertificate {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (b : I → ℝ) (u : I → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧
  (∀ j, ∑ i : I, u i * A i j = 0) ∧
  0 < ∑ i : I, u i * b i

/-- EconCSLib's proved theorem of alternatives, reindexed from `Fin k` to
an arbitrary finite variable type. -/
theorem finite_theorem_of_alternative {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (A : I → J → ℝ) (b : I → ℝ) :
    ¬ FiniteIsFeasible A b ↔
      ∃ u : I → ℝ, FiniteIsCertificate A b u := by
  classical
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let Af : I → Fin (Fintype.card J) → ℝ := fun i k => A i (e.symm k)
  have hsum (f : J → ℝ) :
      (∑ k : Fin (Fintype.card J), f (e.symm k)) =
        ∑ j : J, f j := e.symm.sum_comp f
  have hfeas : FiniteIsFeasible A b ↔ IsFeasible Af b := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨fun k => x (e.symm k), ?_⟩
      intro i
      change b i ≤ ∑ k : Fin (Fintype.card J),
        A i (e.symm k) * x (e.symm k)
      rw [hsum (fun j => A i j * x j)]
      exact hx i
    · rintro ⟨y, hy⟩
      refine ⟨fun j => y (e j), ?_⟩
      intro i
      have hi := hy i
      change b i ≤ ∑ k : Fin (Fintype.card J),
        A i (e.symm k) * y k at hi
      have hsum_apply :
          (∑ k : Fin (Fintype.card J), A i (e.symm k) * y k) =
            ∑ j : J, A i j * y (e j) := by
        calc
          _ = ∑ k : Fin (Fintype.card J),
                A i (e.symm k) * y (e (e.symm k)) := by simp
          _ = ∑ j : J, A i j * y (e j) :=
                hsum (fun j => A i j * y (e j))
      rw [hsum_apply] at hi
      exact hi
  have hcert (u : I → ℝ) :
      IsCertificate Af b u ↔ FiniteIsCertificate A b u := by
    constructor
    · rintro ⟨hu, hzero, hpositive⟩
      refine ⟨hu, ?_, hpositive⟩
      intro j
      simpa [Af] using hzero (e j)
    · rintro ⟨hu, hzero, hpositive⟩
      refine ⟨hu, ?_, hpositive⟩
      intro k
      exact hzero (e.symm k)
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (theorem_of_alternative Af b).mp
      (fun hf => h (hfeas.mpr hf))
    exact ⟨u, (hcert u).mp hu⟩
  · rintro ⟨u, hu⟩
    have hf : HasCertificate Af b := ⟨u, (hcert u).mpr hu⟩
    intro hp
    exact ((theorem_of_alternative Af b).mpr hf) (hfeas.mp hp)

end FairDivision.Optimization
