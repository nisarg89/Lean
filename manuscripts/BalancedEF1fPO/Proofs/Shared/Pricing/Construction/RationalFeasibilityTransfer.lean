import ArithmeticPrograms.LinearProgramming.FiniteLP
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Rat.BigOperators

/-!
# Rational feasibility of rational linear systems

Fourier-Motzkin's theorem of the alternative is already proved over every
linearly ordered field in EconCSLib. A rational system feasible over the
reals is feasible over the rationals: otherwise its rational Farkas
certificate would also certify real infeasibility after casting.
This is the bridge needed to turn a real fractional Pareto improvement into
a rational point of the finite utility-space LP.
-/

set_option autoImplicit false

namespace FairDivision.FE

open EconCSLib.LinearAlgebra

/-- A finite rational weak-inequality system with a real solution has a
rational solution. -/
theorem rational_feasible_of_real_feasible
    {I : Type*} [Fintype I] [DecidableEq I] {c : ℕ}
    (A : I → Fin c → ℚ) (b : I → ℚ)
    (hreal : IsFeasible
      (fun i j => (A i j : ℝ)) (fun i => (b i : ℝ))) :
    IsFeasible A b := by
  by_contra hrat
  obtain ⟨u, hnonneg, hzero, hpos⟩ :=
    (theorem_of_alternative A b).mp hrat
  have hcert : HasCertificate
      (fun i j => (A i j : ℝ)) (fun i => (b i : ℝ)) := by
    refine ⟨fun i => (u i : ℝ), ?_, ?_, ?_⟩
    · intro i
      change (0 : ℝ) ≤ (u i : ℝ)
      exact_mod_cast hnonneg i
    · intro j
      have hcast : (((∑ i, u i * A i j : ℚ) : ℚ) : ℝ) = 0 := by
        exact_mod_cast hzero j
      simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] using hcast
    · have hcast : (0 : ℝ) < (((∑ i, u i * b i : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hpos
      simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] using hcast
  exact feas_cert_disjoint _ _ hreal hcert


/-- A strictly positive rational linear objective can be retained while
moving from a real feasible point to a rational feasible point. -/
theorem rational_positive_objective_of_real
    {I : Type*} [Fintype I] [DecidableEq I] {c : ℕ}
    (A : I → Fin c → ℚ) (b : I → ℚ) (cost : Fin c → ℚ)
    (x : Fin c → ℝ)
    (hx : ∀ i, (b i : ℝ) ≤ ∑ j : Fin c, (A i j : ℝ) * x j)
    (hpos : 0 < ∑ j : Fin c, (cost j : ℝ) * x j) :
    ∃ y : Fin c → ℚ,
      (∀ i, b i ≤ ∑ j : Fin c, A i j * y j) ∧
      0 < ∑ j : Fin c, cost j * y j := by
  obtain ⟨q, hq0R, hqgain⟩ :
      ∃ q : ℚ, (0 : ℝ) < q ∧
        (q : ℝ) < ∑ j : Fin c, (cost j : ℝ) * x j :=
    exists_rat_btwn hpos
  have hq0 : 0 < q := by exact_mod_cast hq0R
  let A' : (I ⊕ Unit) → Fin c → ℚ
    | Sum.inl i, j => A i j
    | Sum.inr _, j => cost j
  let b' : (I ⊕ Unit) → ℚ
    | Sum.inl i => b i
    | Sum.inr _ => q
  have hreal : IsFeasible
      (fun row j => (A' row j : ℝ))
      (fun row => (b' row : ℝ)) := by
    refine ⟨x, ?_⟩
    intro row
    cases row with
    | inl i =>
        simpa [A', b', rowEval] using hx i
    | inr unit =>
        simpa [A', b', rowEval] using le_of_lt hqgain
  obtain ⟨y, hy⟩ := rational_feasible_of_real_feasible A' b' hreal
  refine ⟨y, ?_, ?_⟩
  · intro i
    simpa [A', b', rowEval] using hy (Sum.inl i)
  · have hq := hy (Sum.inr ())
    have hqgain : q ≤ ∑ j : Fin c, cost j * y j := by
      simpa [A', b', rowEval] using hq
    exact lt_of_lt_of_le hq0 hqgain

end FairDivision.FE
