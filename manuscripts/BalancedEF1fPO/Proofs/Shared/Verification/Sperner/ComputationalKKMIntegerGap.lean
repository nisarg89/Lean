import BalancedEF1fPO.Proofs.Shared.Verification.Sperner.ComputationalKKMRecovery
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormUniformGramGap

/-!
# Common-point recovery from an integer LP coincidence variable

This theorem composes the support-independent Gram gap with the already
compiled exact-zero recovery step. The identification of a particular
computational-KKM polyhedron with the standard-form integer LP, and the
bit-costed algorithms finding its optimum and the fully labeled cell, remain
separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- If the computational-KKM coincidence variable is a coordinate of an
optimal basic integer standard-form LP solution, a feasible point strictly
below the uniform Gram gap forces exact coincidence. -/
theorem common_point_of_integer_standard_gap
    {n r c : ℕ} {Aux W : Type*}
    (hn : 0 < n)
    (Q : Fin n → (Fin n → ℚ) → Aux → Prop)
    (witness : Fin n → W)
    (Valid : Fin n → W → (Fin n → ℚ) → Prop)
    (hsound : ∀ i w z, Q i w z → Valid i (witness i) w)
    (δ : ℚ)
    (a₀ : Fin n → Fin n → ℚ) (z₀ : Fin n → Aux)
    (hnear : CommonLabelFeasible Q a₀ z₀ δ)
    (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (B : ℕ) (hentry : ∀ i l, |A i l| ≤ (B : ℤ))
    (xLP : Fin c → ℚ) (j : Fin c)
    (hfeasible : StandardFeasible
      (A.map (Int.castRingHom ℚ)) (fun i => (b i : ℚ)) xLP)
    (hbasic : IsBasicStandardSolution
      (A.map (Int.castRingHom ℚ)) xLP)
    (a : Fin n → Fin n → ℚ) (z : Fin n → Aux) (t : ℚ)
    (hlabel : CommonLabelFeasible Q a z t)
    (hminimal : ∀ a' z' t', CommonLabelFeasible Q a' z' t' → t ≤ t')
    (ht : t = xLP j)
    (hsmall : δ < 1 / ((r.factorial : ℚ) *
      (r * B ^ 2 + 1 : ℕ) ^ r)) :
    ∃ w : Fin n → ℚ, ∀ i, Valid i (witness i) w := by
  have hgap := basic_integer_standard_coordinate_zero_or_ge_uniform
    A b xLP j B hentry hfeasible hbasic
  have htgap : t = 0 ∨
      1 / ((r.factorial : ℚ) * (r * B ^ 2 + 1 : ℕ) ^ r) ≤ t := by
    simpa [ht] using hgap
  exact common_point_of_optimum_gap hn Q witness Valid hsound
    δ _ hsmall a₀ z₀ hnear
    ⟨a, z, t, hlabel, hminimal, htgap⟩

end FairDivision.FE
