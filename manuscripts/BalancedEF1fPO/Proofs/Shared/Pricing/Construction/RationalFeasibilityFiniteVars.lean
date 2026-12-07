import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalFeasibilityTransfer
import Mathlib.Data.Fintype.EquivFin

/-!
# Rational feasibility with arbitrary finite coordinate indices

The compiled `rational_feasible_of_real_feasible` theorem uses `Fin c`
columns. Exact QP KKT systems use tagged primal and multiplier variables.
This is only a finite reindexing of that theorem, so no second
Fourier–Motzkin proof or external LP solver is needed.

This finite reindexing theorem compiles.
-/

set_option autoImplicit false

namespace FairDivision.FE

open EconCSLib.LinearAlgebra

/-- A rational weak system indexed by any finite variable type has a
rational point whenever its cast system has a real point. -/
theorem rational_feasible_finite_vars_of_real
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : I → J → ℚ) (b : I → ℚ)
    (hreal : ∃ x : J → ℝ,
      ∀ i, (b i : ℝ) ≤ ∑ j : J, (A i j : ℝ) * x j) :
    ∃ y : J → ℚ,
      ∀ i, b i ≤ ∑ j : J, A i j * y j := by
  classical
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let Af : I → Fin (Fintype.card J) → ℚ :=
    fun i k => A i (e.symm k)
  have hsumRat (f : J → ℚ) :
      (∑ k : Fin (Fintype.card J), f (e.symm k)) =
        ∑ j : J, f j := e.symm.sum_comp f
  have hsumReal (f : J → ℝ) :
      (∑ k : Fin (Fintype.card J), f (e.symm k)) =
        ∑ j : J, f j := e.symm.sum_comp f
  obtain ⟨x, hx⟩ := hreal
  have hrealFin : IsFeasible
      (fun i k => (Af i k : ℝ)) (fun i => (b i : ℝ)) := by
    refine ⟨fun k => x (e.symm k), ?_⟩
    intro i
    change (b i : ℝ) ≤
      ∑ k : Fin (Fintype.card J),
        (A i (e.symm k) : ℝ) * x (e.symm k)
    rw [hsumReal (fun j => (A i j : ℝ) * x j)]
    exact hx i
  obtain ⟨z, hz⟩ :=
    rational_feasible_of_real_feasible Af b hrealFin
  refine ⟨fun j => z (e j), ?_⟩
  intro i
  have hi := hz i
  change b i ≤ ∑ k : Fin (Fintype.card J),
    A i (e.symm k) * z k at hi
  have hsum :
      (∑ k : Fin (Fintype.card J), A i (e.symm k) * z k) =
        ∑ j : J, A i j * z (e j) := by
    calc
      _ = ∑ k : Fin (Fintype.card J),
            A i (e.symm k) * z (e (e.symm k)) := by simp
      _ = ∑ j : J, A i j * z (e j) :=
            hsumRat (fun j => A i j * z (e j))
  rw [hsum] at hi
  exact hi

end FairDivision.FE
