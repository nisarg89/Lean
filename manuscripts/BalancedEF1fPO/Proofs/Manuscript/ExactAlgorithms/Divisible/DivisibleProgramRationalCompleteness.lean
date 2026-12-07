import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleProgramRowDecoder

/-!
# Rational completeness of a divisible supported-face feasibility program

All constraints of the manuscript's divisible face LP have rational
coefficients. A real allocation satisfying them therefore yields a rational
feasible allocation through the already compiled Farkas transfer.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A real supported and envy-free allocation gives a rational feasible
point of the same finite supported-face LP. -/
theorem exists_rational_divisibleFaceFeasible
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (x : Fin n → Fin m → ℝ)
    (hmass : IsEqualMassFractional x)
    (hef : IsDivisibleEF (fun i g => (v i g : ℝ)) x)
    (hsupport : IsSupportedFace (fun i g => (v i g : ℝ))
      (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)) x) :
    ∃ y : Fin n → Fin m → ℚ,
      RationalDivisibleFaceFeasible v β ζ y := by
  classical
  let A := divisibleProgramA v β ζ
  let b : DivisibleProgramRow n m → ℚ := divisibleProgramB β ζ
  obtain ⟨z, _, hz⟩ :=
    exists_rational_sign_pattern_with_weak_bounds_finite
      (I := Fin 0) (J := DivisibleProgramRow n m)
      (C := Fin n × Fin m)
      (fun i => i.elim0) (fun i => i.elim0)
      A b (fun k => x k.1 k.2)
      (by intro i; exact i.elim0)
      (divisibleProgram_real_feasible v β ζ x hmass hef hsupport)
  exact ⟨(fun i g => z (i, g)),
    rationalDivisibleFaceFeasible_of_program_rows v β ζ z hz⟩

end FairDivision.FE
