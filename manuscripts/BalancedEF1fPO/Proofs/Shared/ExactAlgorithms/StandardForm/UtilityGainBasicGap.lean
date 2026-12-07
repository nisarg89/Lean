import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormGramGap

/-!
# Uniform positive-gain gap for an integer utility-space LP

The manuscript's Pareto-improvement LP has a nonnegative gain variable for
each agent, with objective the sum of those gain variables. This file is the
standard-form arithmetic conclusion: if an attained optimum is positive,
then an optimal basic solution has a positive gain at least the reciprocal
of a uniform integer denominator. The conversion of the utility-space LP
into standard form is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A positive optimum of a bounded integer standard-form LP with a zero-one
objective has a gain of at least the uniform Gram denominator. -/
theorem positive_optimal_standard_gain_ge {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (cost : Fin c → ℚ) (B : ℕ)
    (hentry : ∀ i j, |A i j| ≤ (B : ℤ))
    (hcost : ∀ j, cost j = 0 ∨ cost j = 1)
    (hex : ∃ y : Fin c → ℚ,
      IsOptimalStandardSolution
        (A.map (Int.castRingHom ℚ)) (fun i => (b i : ℚ)) cost y ∧
      0 < standardObjective cost y) :
    ∃ x : Fin c → ℚ,
      IsOptimalStandardSolution
        (A.map (Int.castRingHom ℚ)) (fun i => (b i : ℚ)) cost x ∧
      IsBasicStandardSolution (A.map (Int.castRingHom ℚ)) x ∧
      1 / (((r.factorial : ℕ) : ℚ) *
        (r * B ^ 2 + 1 : ℕ) ^ r) ≤ standardObjective cost x := by
  obtain ⟨y, hy, hypos⟩ := hex
  obtain ⟨x, hx, hbasic⟩ :=
    exists_optimal_basic_standard_solution
      (A.map (Int.castRingHom ℚ)) (fun i => (b i : ℚ)) cost ⟨y, hy⟩
  have hxpos : 0 < standardObjective cost x :=
    lt_of_lt_of_le hypos (hx.2 y hy.1)
  have hterm (j : Fin c) : 0 ≤ cost j * x j := by
    rcases hcost j with hzero | hone
    · simp [hzero]
    · simpa [hone] using hx.1.1 j
  have hpos : ∃ j : Fin c, 0 < cost j * x j := by
    by_contra hnone
    push_neg at hnone
    have hsumle : standardObjective cost x ≤ 0 := by
      unfold standardObjective
      exact Finset.sum_nonpos (fun j _ => hnone j)
    exact (not_le_of_gt hxpos) hsumle
  obtain ⟨j, hjpos⟩ := hpos
  have hjcost : cost j = 1 := by
    rcases hcost j with hzero | hone
    · simp [hzero] at hjpos
    · exact hone
  have hjx : 0 < x j := by simpa [hjcost] using hjpos
  let k := (standardPositiveSupport x).card
  let C := r * B ^ 2 + 1
  have hcard : k ≤ r := basic_positiveSupport_card_le_rows
    (A.map (Int.castRingHom ℚ)) x hbasic
  have hC : 1 ≤ C := by dsimp [C]; omega
  have hdenNat : k.factorial * C ^ k ≤ r.factorial * C ^ r :=
    Nat.mul_le_mul (Nat.factorial_le hcard)
      (pow_le_pow_right₀ hC hcard)
  have hdenQ :
      (((k.factorial : ℕ) : ℚ) * (C : ℚ) ^ k) ≤
      (((r.factorial : ℕ) : ℚ) * (C : ℚ) ^ r) := by
    exact_mod_cast hdenNat
  have hdenpos : (0 : ℚ) <
      (((k.factorial : ℕ) : ℚ) * (C : ℚ) ^ k) := by
    have hCpos : (0 : ℚ) < (C : ℚ) := by exact_mod_cast hC
    positivity
  have hrecip := one_div_le_one_div_of_le hdenpos hdenQ
  have hcoord := positive_basic_integer_standard_coordinate_ge
    A b x j B hentry hx.1 hbasic hjx
  have hsingle : x j ≤ standardObjective cost x := by
    have h := Finset.single_le_sum
      (fun l (_ : l ∈ (Finset.univ : Finset (Fin c))) => hterm l)
      (Finset.mem_univ j)
    simpa [standardObjective, hjcost] using h
  refine ⟨x, hx, hbasic, ?_⟩
  dsimp [C] at hrecip hcoord
  exact le_trans hrecip (le_trans hcoord hsingle)

end FairDivision.FE
