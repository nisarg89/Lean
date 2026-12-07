import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormGramInteger

/-!
# Positive-coordinate gap for integer standard-form LPs

A basic nonnegative rational solution of an integer equality system has a
uniform gap on every positive coordinate. Restrict to its positive columns,
form the integer Gram normal equations, and apply the finite-index Cramer
bound. The coefficient bound is `1 + r * B²`, so this gives a polynomial bit
bound without claiming the manuscript's sharper selected-minor denominator.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A positive coordinate of a basic feasible solution has a Cramer gap using
its positive-support Gram system. -/
theorem positive_basic_integer_standard_coordinate_ge {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (x : Fin c → ℚ) (j : Fin c) (B : ℕ)
    (hentry : ∀ i l, |A i l| ≤ (B : ℤ))
    (hfeasible : StandardFeasible
      (A.map (Int.castRingHom ℚ)) (fun i => (b i : ℚ)) x)
    (hbasic : IsBasicStandardSolution (A.map (Int.castRingHom ℚ)) x)
    (hj : 0 < x j) :
    1 / (((standardPositiveSupport x).card.factorial : ℚ) *
      (r * B ^ 2 + 1 : ℕ) ^ (standardPositiveSupport x).card) ≤ x j := by
  classical
  let S := standardPositiveSupport x
  let Aq : Matrix (Fin r) (Fin c) ℚ := A.map (Int.castRingHom ℚ)
  let C : Matrix (Fin r) S ℚ := standardRestrictedMatrix Aq S
  let G : Matrix S S ℤ := integerRestrictedGram A S
  let z : S → ℚ := fun l => x l.val
  have hjS : j ∈ S := by simp [S, standardPositiveSupport, hj]
  have hCsolve : C.mulVec z = fun i => (b i : ℚ) := by
    calc
      C.mulVec z = Aq.mulVec (standardExtendZero S z) :=
        (standardRestricted_mulVec Aq S z).symm
      _ = Aq.mulVec x := by
        rw [standardExtendZero_positiveSupport x hfeasible.1]
      _ = fun i => (b i : ℚ) := hfeasible.2
  have hGq : ((G.map (Int.castRingHom ℚ)).det) ≠ 0 := by
    dsimp only [G]
    rw [integerRestrictedGram_cast]
    exact basic_restricted_gram_det_ne_zero Aq x hbasic
  have hGdet : G.det ≠ 0 := by
    intro hz
    apply hGq
    change (G.map (fun a : ℤ => (a : ℚ))).det = 0
    rw [← Int.cast_det]
    exact_mod_cast hz
  have hGsolve : (G.map (Int.castRingHom ℚ)).mulVec z =
      fun l => (integerRestrictedGramRhs A b S l : ℚ) := by
    dsimp only [G]
    rw [integerRestrictedGram_cast, ← Matrix.mulVec_mulVec, hCsolve]
    exact (integerRestrictedGramRhs_cast A b S).symm
  have hentryG (u v : S) :
      |G u v| ≤ ((r * B ^ 2 + 1 : ℕ) : ℤ) := by
    calc
      |G u v| ≤ (r : ℤ) * (B : ℤ) ^ 2 :=
        integerRestrictedGram_entry_abs_le A S B hentry u v
      _ ≤ ((r * B ^ 2 + 1 : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
        omega
  have hBpos : 0 < r * B ^ 2 + 1 := Nat.succ_pos _
  have hgap := positive_integer_basis_coordinate_ge_fintype
    G (integerRestrictedGramRhs A b S) z ⟨j, hjS⟩
    (r * B ^ 2 + 1) hBpos hentryG hGdet hGsolve hj
  simpa [S, z] using hgap

/-- Zero-or-gap form used by computational KKM's coincidence variable. -/
theorem basic_integer_standard_coordinate_zero_or_ge {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (x : Fin c → ℚ) (j : Fin c) (B : ℕ)
    (hentry : ∀ i l, |A i l| ≤ (B : ℤ))
    (hfeasible : StandardFeasible
      (A.map (Int.castRingHom ℚ)) (fun i => (b i : ℚ)) x)
    (hbasic : IsBasicStandardSolution (A.map (Int.castRingHom ℚ)) x) :
    x j = 0 ∨
      1 / (((standardPositiveSupport x).card.factorial : ℚ) *
        (r * B ^ 2 + 1 : ℕ) ^ (standardPositiveSupport x).card) ≤ x j := by
  by_cases hj : 0 < x j
  · exact Or.inr <|
      positive_basic_integer_standard_coordinate_ge A b x j B
        hentry hfeasible hbasic hj
  · exact Or.inl (le_antisymm (le_of_not_gt hj) (hfeasible.1 j))

end FairDivision.FE
