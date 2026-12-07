import EconCSLib.Math.LinearProgramming.StrongDuality
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic

/-!
# Strong duality with arbitrary finite variable indices

EconCSLib's proved finite LP theorem indexes variables by `Fin k` because its
Farkas proof uses induction on the number of variables. Fair-division
variables are naturally indexed by agent-item pairs, so this module
transports the theorem across `Fintype.equivFin`.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Finite LP strong duality with an arbitrary finite variable type. The
primal minimizes `c · x` under `A x ≥ b` and `x ≥ 0`. -/
theorem lp_strong_duality_finite {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ) (d : ℝ)
    (hfeas : ∃ x : J → ℝ,
      (∀ i, b i ≤ ∑ j : J, A i j * x j) ∧ (∀ j, 0 ≤ x j))
    (hbound : ∀ x : J → ℝ,
      (∀ i, b i ≤ ∑ j : J, A i j * x j) →
      (∀ j, 0 ≤ x j) → d ≤ ∑ j : J, c j * x j) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧
      (∀ j : J, ∑ i : I, u i * A i j ≤ c j) ∧
      d ≤ ∑ i : I, u i * b i := by
  classical
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let Af : I → Fin (Fintype.card J) → ℝ := fun i k => A i (e.symm k)
  let cf : Fin (Fintype.card J) → ℝ := fun k => c (e.symm k)
  have hsum (f : J → ℝ) :
      (∑ k : Fin (Fintype.card J), f (e.symm k)) =
        ∑ j : J, f j := e.symm.sum_comp f
  have hfeas' : EconCSLib.LinearProgramming.PrimalFeasible Af b := by
    obtain ⟨x, hx, hnonneg⟩ := hfeas
    refine ⟨fun k => x (e.symm k), ?_, ?_⟩
    · intro i
      change b i ≤ ∑ k : Fin (Fintype.card J),
        A i (e.symm k) * x (e.symm k)
      rw [hsum (fun j => A i j * x j)]
      exact hx i
    · intro k
      exact hnonneg (e.symm k)
  have hbound' : ∀ z : Fin (Fintype.card J) → ℝ,
      (∀ i, b i ≤ ∑ k, Af i k * z k) →
      (∀ k, 0 ≤ z k) → d ≤ ∑ k, cf k * z k := by
    intro z hz hnonneg
    let x : J → ℝ := fun j => z (e j)
    have hzrew (k : Fin (Fintype.card J)) : z k = x (e.symm k) := by
      simp [x]
    have hx (i : I) : b i ≤ ∑ j : J, A i j * x j := by
      have hi := hz i
      change b i ≤ ∑ k : Fin (Fintype.card J),
        A i (e.symm k) * z k at hi
      simp_rw [hzrew] at hi
      rw [hsum (fun j => A i j * x j)] at hi
      exact hi
    have hcost : (∑ k : Fin (Fintype.card J), cf k * z k) =
        ∑ j : J, c j * x j := by
      change (∑ k : Fin (Fintype.card J), c (e.symm k) * z k) = _
      simp_rw [hzrew]
      exact hsum (fun j => c j * x j)
    rw [hcost]
    exact hbound x hx (fun j => hnonneg (e j))
  obtain ⟨u, ⟨hu, hcol⟩, hval⟩ :=
    EconCSLib.LinearProgramming.lp_strong_duality Af b cf d hfeas' hbound'
  refine ⟨u, hu, ?_, hval⟩
  intro j
  have h := hcol (e j)
  simpa [Af, cf] using h

end FairDivision.Optimization
