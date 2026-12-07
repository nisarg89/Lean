import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdIdealWindowResidual

/-!
# Actual versus ideal target residual in Claim 3

The finite market account supplies actual revenue and actual wire payment.
The ideal account supplies the clipped incoming threshold sum. This
triangle inequality combines those two independently audited errors;
it does not assume the actual and ideal payments are equal.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

theorem actualResidual_of_idealWindow_error
    (R Rideal W Wideal b c clipped revenueError wireError
      idealError : ℝ)
    (hR : |R - Rideal| ≤ revenueError)
    (hW : |W - Wideal| ≤ wireError)
    (hIdeal :
      |(Rideal - b - c - Wideal) / 2 -
        (clipped - 1 / 2)| ≤ idealError) :
    |(R - b - c - W) / 2 - (clipped - 1 / 2)| ≤
      (revenueError + wireError) / 2 + idealError := by
  let a : ℝ := (R - b - c - W) / 2
  let q : ℝ := (Rideal - b - c - Wideal) / 2
  let t : ℝ := clipped - 1 / 2
  have hactual : |a - q| ≤ (revenueError + wireError) / 2 := by
    rcases abs_le.mp hR with ⟨hRlo, hRhi⟩
    rcases abs_le.mp hW with ⟨hWlo, hWhi⟩
    apply abs_le.mpr
    constructor <;> dsimp [a, q] <;> linarith
  have htarget : |q - t| ≤ idealError := hIdeal
  calc
    |a - t| = |(a - q) + (q - t)| := by ring
    _ ≤ |a - q| + |q - t| := abs_add_le _ _
    _ ≤ (revenueError + wireError) / 2 + idealError := by
      linarith

end FairDivision.FE.Hardness
