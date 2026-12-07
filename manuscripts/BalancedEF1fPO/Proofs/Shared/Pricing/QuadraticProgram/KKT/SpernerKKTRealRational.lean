import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTRationalLift

/-!
# Rationalize a real active-row KKT certificate

The real active-set KKT tuple satisfies the rational weak system from
`SpernerKKTLinearSystem`; Fourier–Motzkin/Farkas transfers feasibility to
`ℚ`. Decoding gives rational primal coordinates and rational nonnegative
active multipliers satisfying the same equations. The active set itself is
fixed throughout. This is mathematical rationality, not a complexity
bound or an algorithm.

This module and the focused rational KKT necessity audit compile with only standard Lean axioms.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Rational primal and multiplier solutions exist whenever the fixed
rational active-set KKT equations have a real solution. -/
theorem finiteKKT_rational_of_real
    {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ)
    (active : Finset R)
    (yReal : V → ℝ) (μReal : active → ℝ)
    (hprimal : ∀ r : R, (b r : ℝ) ≤
      ∑ j : V, (A r j : ℝ) * yReal j)
    (hmultiplier : ∀ a : active, 0 ≤ μReal a)
    (hstation : ∀ j : V,
      (Q j : ℝ) * yReal j + (c j : ℝ) =
        ∑ a : active, (A a.1 j : ℝ) * μReal a)
    (htight : ∀ a : active,
      (∑ j : V, (A a.1 j : ℝ) * yReal j) = (b a.1 : ℝ)) :
    ∃ (y : V → ℚ) (μ : active → ℚ),
      (∀ r : R, b r ≤ ∑ j : V, A r j * y j) ∧
      (∀ a : active, 0 ≤ μ a) ∧
      (∀ j : V, Q j * y j + c j =
        ∑ a : active, A a.1 j * μ a) ∧
      (∀ a : active,
        (∑ j : V, A a.1 j * y j) = b a.1) := by
  classical
  let zReal : FiniteKKTColumn V R active → ℝ :=
    finiteKKTPoint active yReal μReal
  have hrealSystem :
      ∃ z : FiniteKKTColumn V R active → ℝ,
        ∀ row : FiniteKKTRow V R active,
          ((finiteKKTRhs c b active row : ℚ) : ℝ) ≤
            ∑ col : FiniteKKTColumn V R active,
              ((finiteKKTMatrix Q A active row col : ℚ) : ℝ) * z col := by
    refine ⟨zReal, ?_⟩
    have hdecoded :
        FiniteKKTWeakSystem (Rat.castHom ℝ)
          Q c A b active zReal :=
      (finiteKKTWeakSystem_iff (Rat.castHom ℝ)
        Q c A b active zReal).mpr
        ⟨hprimal, hmultiplier, hstation, htight⟩
    exact hdecoded
  obtain ⟨zRat, hzRat⟩ :=
    finiteKKTWeakSystem_rational_of_real
      Q c A b active hrealSystem
  have hratSystem :
      FiniteKKTWeakSystem (RingHom.id ℚ)
        Q c A b active zRat := hzRat
  obtain ⟨hp, hm, hs, ht⟩ :=
    (finiteKKTWeakSystem_iff (RingHom.id ℚ)
      Q c A b active zRat).mp hratSystem
  refine ⟨(fun j => zRat (.inl j)),
    (fun a => zRat (.inr a)), hp, hm, hs, ht⟩

end FairDivision.FE
