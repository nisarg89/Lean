import BalancedEF1fPO.Proofs.Shared.Verification.Sperner.ComputationalKKMIntegerGap
import BalancedEF1fPO.Proofs.Shared.Verification.Sperner.ComputationalKKMGramMesh

/-!
# Exact computational-KKM recovery at the uniform Gram mesh

This packages the compiled uniform integer-LP gap and the power-of-two mesh
choice into the exact common-point conclusion. The existence and effective
construction of a fully labeled cell, together with the standard-form LP
translation, remain explicit premises.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A fully labeled cell at the uniform Gram mesh, paired with an optimal
basic integer standard-form LP whose distinguished coordinate is the
coincidence objective, yields an exact common point. -/
theorem common_point_of_integer_standard_gram_mesh
    {n r c : ℕ} {Aux W : Type*}
    (hn : 0 < n)
    (Q : Fin n → (Fin n → ℚ) → Aux → Prop)
    (witness : Fin n → W)
    (Valid : Fin n → W → (Fin n → ℚ) → Prop)
    (hsound : ∀ i w z, Q i w z → Valid i (witness i) w)
    (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (B : ℕ) (hentry : ∀ i l, |A i l| ≤ (B : ℤ))
    (a₀ : Fin n → Fin n → ℚ) (z₀ : Fin n → Aux)
    (hnear : CommonLabelFeasible Q a₀ z₀
      ((2 * (n : ℚ)) /
        (spernerMeshScale n (gramGapDenominator r B) : ℚ)))
    (xLP : Fin c → ℚ) (j : Fin c)
    (hfeasible : StandardFeasible
      (A.map (Int.castRingHom ℚ)) (fun i => (b i : ℚ)) xLP)
    (hbasic : IsBasicStandardSolution
      (A.map (Int.castRingHom ℚ)) xLP)
    (a : Fin n → Fin n → ℚ) (z : Fin n → Aux) (t : ℚ)
    (hlabel : CommonLabelFeasible Q a z t)
    (hminimal : ∀ a' z' t', CommonLabelFeasible Q a' z' t' → t ≤ t')
    (ht : t = xLP j) :
    ∃ w : Fin n → ℚ, ∀ i, Valid i (witness i) w := by
  have hden : (gramGapDenominator r B : ℚ) =
      (r.factorial : ℚ) * (r * B ^ 2 + 1 : ℕ) ^ r := by
    simp [gramGapDenominator]
  have hsmall := gramSpernerMesh_below_gap n r B
  rw [hden] at hsmall
  exact common_point_of_integer_standard_gap hn Q witness Valid hsound
    _ a₀ z₀ hnear A b B hentry xLP j hfeasible hbasic
    a z t hlabel hminimal ht hsmall

end FairDivision.FE
