import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedCounts
import Mathlib.Tactic

/-!
# Polynomial copy count in the Section 4 reduction

The paper only requires `k` to exceed a displayed quadratic expression.
Here the fixed constant is separated from the source size `n`, and the
copy count is written as an explicit degree-two polynomial in `n`.
The coefficient may be fixed once for each approximation target.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The copy count used for an `n`-agent source after `d`, `T`, and the
integer coefficient `C` have been fixed. -/
def expandedPolynomialCopyCount (d T C n : ℕ) : ℕ :=
  d * (C * (n + 1) ^ 2 + 2 * T + interpolationCount n T + 2)

/-- The paper's interpolation count is at most `2Tn`. -/
theorem interpolationCount_le_twice (n T : ℕ) :
    interpolationCount n T ≤ n * (2 * T) := by
  unfold interpolationCount
  exact Nat.mul_le_mul_left n (Nat.sub_le _ _)

/-- A fixed coefficient satisfying the displayed copy budget exists.
It depends on `ζ`, `d`, `T`, and `M`, but not on `n`. -/
theorem exists_expandedRecovery_polynomialCoefficient
    {d T : ℕ} {M ζ : ℝ}
    (hd : 0 < d) (hM : 0 ≤ M) (hζ : 0 < ζ) :
    ∃ C : ℕ,
      200 * M * (2 * (T : ℝ) + 1) ≤
        ζ * (d : ℝ) * (C : ℝ) := by
  have hdreal : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdenom : 0 < ζ * (d : ℝ) := mul_pos hζ hdreal
  obtain ⟨C, hC⟩ :=
    exists_nat_gt
      (200 * M * (2 * (T : ℝ) + 1) /
        (ζ * (d : ℝ)))
  refine ⟨C, ?_⟩
  have h := (div_lt_iff₀ hdenom).1 hC
  nlinarith

/-- The explicit polynomial copy count meets the manuscript's two
geometric conditions and its aggregate rounding budget. -/
theorem expandedPolynomialCopyCount_spec
    (n d T C : ℕ) (hd : 0 < d)
    (M ζ : ℝ) (hM : 0 ≤ M) (hζ : 0 < ζ)
    (hC : 200 * M * (2 * (T : ℝ) + 1) ≤
      ζ * (d : ℝ) * (C : ℝ)) :
    let k := expandedPolynomialCopyCount d T C n
    0 < k ∧ d ∣ k ∧ 2 * T ≤ k ∧
      interpolationCount n T + 1 < k ∧
      100 * M * (2 * (n : ℝ) + 1) *
        ((interpolationCount n T : ℝ) + 1) ≤
          ζ * (k : ℝ) := by
  let I : ℕ := interpolationCount n T
  let B : ℕ := C * (n + 1) ^ 2 + 2 * T + I + 2
  let k : ℕ := expandedPolynomialCopyCount d T C n
  have hkform : k = d * B := rfl
  have hBpos : 0 < B := by dsimp [B]; omega
  have hk : 0 < k := by
    rw [hkform]
    exact Nat.mul_pos hd hBpos
  have hdiv : d ∣ k := ⟨B, hkform⟩
  have hBle : B ≤ k := by
    rw [hkform]
    exact Nat.le_mul_of_pos_left B hd
  have hTtwo : 2 * T ≤ k := by
    have h : 2 * T ≤ B := by dsimp [B]; omega
    exact h.trans hBle
  have hgap : I + 1 < k := by
    have h : I + 1 < B := by dsimp [B]; omega
    exact lt_of_lt_of_le h hBle
  have hIle : I ≤ n * (2 * T) :=
    interpolationCount_le_twice n T
  have hIreal : (I : ℝ) ≤ (n : ℝ) * (2 * (T : ℝ)) := by
    exact_mod_cast hIle
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hIbound : (I : ℝ) + 1 ≤
      (2 * (T : ℝ) + 1) * ((n : ℝ) + 1) := by
    nlinarith [hIreal]
  have hnBound : 2 * (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
    nlinarith
  have hcoef :
      100 * M * (2 * (n : ℝ) + 1) * ((I : ℝ) + 1) ≤
        200 * M * (2 * (T : ℝ) + 1) *
          ((n : ℝ) + 1) ^ 2 := by
    have hA : 0 ≤ 100 * M := by positivity
    have hI0 : 0 ≤ (I : ℝ) + 1 := by positivity
    have hB0 : 0 ≤ 100 * M * (2 * ((n : ℝ) + 1)) := by positivity
    calc
      100 * M * (2 * (n : ℝ) + 1) * ((I : ℝ) + 1) ≤
          100 * M * (2 * ((n : ℝ) + 1)) *
            ((I : ℝ) + 1) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnBound hA) hI0
      _ ≤ 100 * M * (2 * ((n : ℝ) + 1)) *
            ((2 * (T : ℝ) + 1) * ((n : ℝ) + 1)) := by
              exact mul_le_mul_of_nonneg_left hIbound hB0
      _ = 200 * M * (2 * (T : ℝ) + 1) *
            ((n : ℝ) + 1) ^ 2 := by ring
  have hnSquare : 0 ≤ ((n : ℝ) + 1) ^ 2 := sq_nonneg _
  have hCscaled := mul_le_mul_of_nonneg_right hC hnSquare
  have hKlower : d * C * (n + 1) ^ 2 ≤ k := by
    rw [hkform]
    dsimp [B]
    nlinarith
  have hKlowerReal :
      (d : ℝ) * (C : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ (k : ℝ) := by
    exact_mod_cast hKlower
  have hbudget :
      100 * M * (2 * (n : ℝ) + 1) * ((I : ℝ) + 1) ≤
        ζ * (k : ℝ) := by
    calc
      100 * M * (2 * (n : ℝ) + 1) * ((I : ℝ) + 1) ≤
          200 * M * (2 * (T : ℝ) + 1) *
            ((n : ℝ) + 1) ^ 2 := hcoef
      _ ≤ ζ * (d : ℝ) * (C : ℝ) *
            ((n : ℝ) + 1) ^ 2 := by nlinarith [hCscaled]
      _ ≤ ζ * (k : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hKlowerReal
          (le_of_lt hζ)]
  change 0 < k ∧ d ∣ k ∧ 2 * T ≤ k ∧
    interpolationCount n T + 1 < k ∧
    100 * M * (2 * (n : ℝ) + 1) *
      ((interpolationCount n T : ℝ) + 1) ≤
        ζ * (k : ℝ)
  exact ⟨hk, hdiv, hTtwo, by simpa only [I] using hgap,
    by simpa only [I] using hbudget⟩

end FairDivision.FE.Hardness
