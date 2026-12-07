import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedPolynomialParameters
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessReciprocalDimension
import Mathlib.Tactic

/-!
# Effective fixed scales for a rational hardness gap

The hardness theorem fixes a positive rational accuracy. Consequently
its large constants can be computed once with rational ceiling, instead
of choosing natural numbers by a noncomputable Archimedean witness.
The associated copy count remains the explicit quadratic polynomial in
`n` from `HardnessExpandedPolynomialCopyCount`.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The manuscript's market threshold, as rational data. -/
def expandedRationalRho (ζ : ℚ) : ℚ :=
  min (ζ / 100) (1 / 100)

/-- The interpolation length, fixed for a rational gap. -/
def expandedRationalInterpolation (ζ : ℚ) : ℕ :=
  Nat.ceil
    (100 * (144 * (expandedRationalDimension ζ : ℚ)) /
      expandedRationalRho ζ) + 1

/-- A fixed coefficient for the quadratic number of copies. -/
def expandedRationalCopyCoefficient (ζ : ℚ) : ℕ :=
  Nat.ceil
    (200 * (144 * (expandedRationalDimension ζ : ℚ)) *
      (2 * (expandedRationalInterpolation ζ : ℚ) + 1) /
      (ζ * (expandedRationalDimension ζ : ℚ))) + 1

/-- The rational interpolation length meets the paper's threshold. -/
theorem expandedRationalInterpolation_spec
    {ζ : ℚ} (hζ : 0 < ζ) :
    let d := expandedRationalDimension ζ
    let ρ := expandedRationalRho ζ
    let M : ℚ := 144 * (d : ℚ)
    0 < ρ ∧ ρ ≤ 1 / 100 ∧ ρ ≤ ζ / 100 ∧
      0 < expandedRationalInterpolation ζ ∧
      100 * M / ρ ≤ (expandedRationalInterpolation ζ : ℚ) := by
  let d := expandedRationalDimension ζ
  let ρ := expandedRationalRho ζ
  let M : ℚ := 144 * (d : ℚ)
  have hρ : 0 < ρ := by
    dsimp [ρ, expandedRationalRho]
    exact lt_min (by positivity) (by norm_num)
  have hρsmall : ρ ≤ 1 / 100 := by
    dsimp [ρ, expandedRationalRho]
    exact min_le_right _ _
  have hρζ : ρ ≤ ζ / 100 := by
    dsimp [ρ, expandedRationalRho]
    exact min_le_left _ _
  have hceil :
      100 * M / ρ ≤
        (Nat.ceil (100 * M / ρ) : ℚ) := Nat.le_ceil _
  have hTbound : 100 * M / ρ ≤
      (expandedRationalInterpolation ζ : ℚ) := by
    dsimp [expandedRationalInterpolation, M, d, ρ]
    push_cast
    exact hceil.trans (by
      dsimp [M, d, ρ]
      linarith)
  have hT : 0 < expandedRationalInterpolation ζ := by
    dsimp [expandedRationalInterpolation]
    omega
  exact ⟨hρ, hρsmall, hρζ, hT, hTbound⟩

/-- The fixed rational coefficient absorbs the quadratic rounding
budget for every source size. -/
theorem expandedRationalCopyCoefficient_spec
    {ζ : ℚ} (hζ : 0 < ζ) :
    let d := expandedRationalDimension ζ
    let T := expandedRationalInterpolation ζ
    let M : ℚ := 144 * (d : ℚ)
    200 * M * (2 * (T : ℚ) + 1) ≤
      ζ * (d : ℚ) * (expandedRationalCopyCoefficient ζ : ℚ) := by
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let M : ℚ := 144 * (d : ℚ)
  have hd : 0 < d := (expandedRationalDimension_spec hζ).1
  have hdreal : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hdenom : 0 < ζ * (d : ℚ) := mul_pos hζ hdreal
  have hceil :
      200 * M * (2 * (T : ℚ) + 1) /
          (ζ * (d : ℚ)) ≤
        (Nat.ceil (200 * M * (2 * (T : ℚ) + 1) /
          (ζ * (d : ℚ))) : ℚ) := Nat.le_ceil _
  have hC :
      200 * M * (2 * (T : ℚ) + 1) /
          (ζ * (d : ℚ)) ≤
        (expandedRationalCopyCoefficient ζ : ℚ) := by
    dsimp [expandedRationalCopyCoefficient, M, d, T]
    push_cast
    exact hceil.trans (by
      dsimp [M, d, T]
      linarith)
  exact (div_le_iff₀' hdenom).1 hC

/-- The interpolation length is positive even before fixing the target. -/
theorem expandedRationalInterpolation_pos (ζ : ℚ) :
    0 < expandedRationalInterpolation ζ := by
  dsimp [expandedRationalInterpolation]
  omega

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

/-- Transfer the effective rational constants to the real-valued
expanded market. This lets the market construction use the same
computable `d`, `T`, and `C` as the word-level reduction. -/
theorem expandedRationalScales_real_spec
    {ζ : ℚ} (hζ : 0 < ζ) :
    let d := expandedRationalDimension ζ
    let T := expandedRationalInterpolation ζ
    let C := expandedRationalCopyCoefficient ζ
    let ρ : ℝ := min ((ζ : ℝ) / 100) (1 / 100)
    let M : ℝ := 144 * (d : ℝ)
    0 < d ∧ 0 < T ∧ 0 < ρ ∧ ρ ≤ 1 / 100 ∧
      ρ ≤ (ζ : ℝ) / 100 ∧
      1 / (d : ℝ) ≤ 1 / 1200 ∧
      1 / (d : ℝ) ≤ (ζ : ℝ) / 100 ∧
      100 * M / ρ ≤ (T : ℝ) ∧
      200 * M * (2 * (T : ℝ) + 1) ≤
        (ζ : ℝ) * (d : ℝ) * (C : ℝ) := by
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let C := expandedRationalCopyCoefficient ζ
  let ρq := expandedRationalRho ζ
  let ρ : ℝ := min ((ζ : ℝ) / 100) (1 / 100)
  let M : ℝ := 144 * (d : ℝ)
  have hρcast : (ρq : ℝ) = ρ := by
    dsimp [ρq, ρ, expandedRationalRho]
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_min (K := ℝ) (ζ / 100) (1 / 100))
  have hD := expandedRationalDimension_spec hζ
  change 0 < d ∧ 1 / (d : ℚ) ≤ 1 / 1200 ∧
    1 / (d : ℚ) ≤ ζ / 100 at hD
  obtain ⟨hd, hθsmallQ, hθζQ⟩ := hD
  have hTspec := expandedRationalInterpolation_spec hζ
  change 0 < ρq ∧ ρq ≤ 1 / 100 ∧
    ρq ≤ ζ / 100 ∧ 0 < T ∧
    100 * (144 * (d : ℚ)) / ρq ≤ (T : ℚ)
      at hTspec
  obtain ⟨hρQ, hρsmallQ, hρζQ, hT, hTlargeQ⟩ := hTspec
  have hCspec := expandedRationalCopyCoefficient_spec hζ
  change 200 * (144 * (d : ℚ)) * (2 * (T : ℚ) + 1) ≤
    ζ * (d : ℚ) * (C : ℚ) at hCspec
  have hρ : 0 < ρ := by
    rw [← hρcast]
    exact_mod_cast hρQ
  have hρsmall : ρ ≤ 1 / 100 := by
    rw [← hρcast]
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      ((Rat.cast_le (K := ℝ)).2 hρsmallQ)
  have hρζ : ρ ≤ (ζ : ℝ) / 100 := by
    rw [← hρcast]
    exact_mod_cast hρζQ
  have hθsmall : 1 / (d : ℝ) ≤ 1 / 1200 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_natCast] using ((Rat.cast_le (K := ℝ)).2 hθsmallQ)
  have hθζ : 1 / (d : ℝ) ≤ (ζ : ℝ) / 100 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_natCast] using ((Rat.cast_le (K := ℝ)).2 hθζQ)
  have hTlarge : 100 * M / ρ ≤ (T : ℝ) := by
    rw [← hρcast]
    dsimp [M]
    exact_mod_cast hTlargeQ
  have hCbound :
      200 * M * (2 * (T : ℝ) + 1) ≤
        (ζ : ℝ) * (d : ℝ) * (C : ℝ) := by
    dsimp [M]
    exact_mod_cast hCspec
  exact ⟨hd, hT, hρ, hρsmall, hρζ, hθsmall,
    hθζ, hTlarge, hCbound⟩

end FairDivision.FE.Hardness
