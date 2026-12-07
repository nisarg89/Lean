import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleFaceTransport

/-!
# Rational feasibility program for divisible supported faces

This is the exact finite rational LP queried on each comparison face in FE
Section 5. The constraints encode equal mass, envy-freeness, and zero flow
outside the maximizing-recipient sets. Every feasible rational output is an
exact real balanced EF and PO allocation when the face weights are positive.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Rational constraints of the manuscript's supported-pair divisible
feasibility program, written directly in finite coordinates. -/
def RationalDivisibleFaceFeasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ)
    (y : Fin n → Fin m → ℚ) : Prop :=
  (∀ i g, 0 ≤ y i g) ∧
  (∀ g, ∑ i : Fin n, y i g = 1) ∧
  (∀ i, ∑ g : Fin m, y i g = (m : ℚ) / (n : ℚ)) ∧
  (∀ i j : Fin n,
    (∑ g : Fin m, y j g * v i g) ≤
      ∑ g : Fin m, y i g * v i g) ∧
  (∀ i g, y i g ≠ 0 → ∀ j : Fin n,
    β j * v j g - ζ j ≤ β i * v i g - ζ i)

/-- Exact soundness of the rational supported-face LP. The output is
Pareto optimal among all real equal-mass fractional allocations. -/
theorem rationalDivisibleFaceFeasible_EF_PO
    {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ)
    (y : Fin n → Fin m → ℚ)
    (hβ : ∀ i, 0 < β i)
    (hy : RationalDivisibleFaceFeasible v β ζ y) :
    IsDivisibleEF
      (fun i g => (v i g : ℝ))
      (fun i g => (y i g : ℝ)) ∧
    IsDivisiblePO
      (fun i g => (v i g : ℝ))
      (fun i g => (y i g : ℝ)) := by
  have hmass : IsEqualMassFractional
      (fun i g => (y i g : ℝ)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i g
      change (0 : ℝ) ≤ (y i g : ℝ)
      exact_mod_cast hy.1 i g
    · intro g
      change (∑ i : Fin n, (y i g : ℝ)) = 1
      exact_mod_cast hy.2.1 g
    · intro i
      change (∑ g : Fin m, (y i g : ℝ)) =
        (m : ℝ) / (n : ℝ)
      have hcast := congrArg (fun q : ℚ => (q : ℝ)) (hy.2.2.1 i)
      simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_natCast] using hcast
  have hef : IsDivisibleEF
      (fun i g => (v i g : ℝ))
      (fun i g => (y i g : ℝ)) := by
    intro i j
    have h := hy.2.2.2.1 i j
    unfold fractionalValue
    change (∑ g : Fin m, (y j g : ℝ) * (v i g : ℝ)) ≤
      ∑ g : Fin m, (y i g : ℝ) * (v i g : ℝ)
    exact_mod_cast h
  have hsupport : IsSupportedFace
      (fun i g => (v i g : ℝ))
      (fun i => (β i : ℝ))
      (fun i => (ζ i : ℝ))
      (fun i g => (y i g : ℝ)) := by
    intro i g hig j
    have higq : y i g ≠ 0 := by
      change (y i g : ℝ) ≠ 0 at hig
      exact_mod_cast hig
    have h := hy.2.2.2.2 i g higq j
    change (β j : ℝ) * (v j g : ℝ) - (ζ j : ℝ) ≤
      (β i : ℝ) * (v i g : ℝ) - (ζ i : ℝ)
    exact_mod_cast h
  exact divisibleEFPO_of_supportedFace hn
    (fun i g => (v i g : ℝ))
    (fun i => (β i : ℝ))
    (fun i => (ζ i : ℝ))
    (fun i => by
      change (0 : ℝ) < (β i : ℝ)
      exact_mod_cast hβ i)
    (fun i g => (y i g : ℝ)) hmass hef hsupport

end FairDivision.FE
