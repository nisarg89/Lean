import Mathlib.Tactic

/-! # The original computable reciprocal choice, independent of either market -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A computable reciprocal for the manuscript's small `θ`. -/
def expandedRationalDimension (ζ : ℚ) : ℕ :=
  Nat.ceil (max (1200 : ℚ) (100 / ζ)) + 1

/-- The rational dimension choice meets both small-`θ` inequalities. -/
theorem expandedRationalDimension_spec
    {ζ : ℚ} (hζ : 0 < ζ) :
    let d := expandedRationalDimension ζ
    0 < d ∧ 1 / (d : ℚ) ≤ 1 / 1200 ∧
      1 / (d : ℚ) ≤ ζ / 100 := by
  let d := expandedRationalDimension ζ
  have hceil :
      max (1200 : ℚ) (100 / ζ) ≤
        (Nat.ceil (max (1200 : ℚ) (100 / ζ)) : ℚ) :=
    Nat.le_ceil _
  have hd1200 : (1200 : ℚ) < d := by
    have hleft : (1200 : ℚ) ≤
        (Nat.ceil (max (1200 : ℚ) (100 / ζ)) : ℚ) :=
      (le_max_left _ _).trans hceil
    dsimp [d, expandedRationalDimension]
    push_cast
    linarith
  have hdζ : 100 / ζ < (d : ℚ) := by
    have hright : 100 / ζ ≤
        (Nat.ceil (max (1200 : ℚ) (100 / ζ)) : ℚ) :=
      (le_max_right _ _).trans hceil
    dsimp [d, expandedRationalDimension]
    push_cast
    linarith
  have hdpos : (0 : ℚ) < d := by linarith
  have hd : 0 < d := Nat.cast_pos.mp hdpos
  have hsmall : 1 / (d : ℚ) ≤ 1 / 1200 := by
    apply (div_le_div_iff₀ hdpos (by norm_num : (0 : ℚ) < 1200)).2
    nlinarith [hd1200]
  have htarget : 1 / (d : ℚ) ≤ ζ / 100 := by
    apply (div_le_div_iff₀ hdpos (by norm_num : (0 : ℚ) < 100)).2
    have h := (div_lt_iff₀ hζ).1 hdζ
    nlinarith
  exact ⟨hd, hsmall, htarget⟩


end FairDivision.FE.Hardness
