import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyProjectionCore
import Mathlib.Data.Rat.Cast.Order

/-! # One exact rational interpretation of copied population averaging -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.CopyProjection

/-- The SAME rational finite average, at an arbitrary interior count. -/
def projectedRat {n k L : ℕ}
    (original : Fin n → Fin k → Fin n → Fin k → ℚ)
    (interior : Fin n → Fin L → Fin n → Fin k → ℚ) (i g : Fin n) : ℚ :=
  (∑ c : Fin k, ((∑ a : Fin k, original i a g c) +
    (∑ t : Fin L, interior i t g c))) / (k : ℚ)

/-- The original cast-of-finite-average proof, independent of L. -/
theorem projectedRat_cast {n k L : ℕ}
    (original : Fin n → Fin k → Fin n → Fin k → ℚ)
    (interior : Fin n → Fin L → Fin n → Fin k → ℚ) (i g : Fin n) :
    (projectedRat original interior i g : ℝ) =
      projected (fun i a g c => (original i a g c : ℝ))
        (fun i t g c => (interior i t g c : ℝ)) i g := by
  simp only [projectedRat, projected, Rat.cast_div, Rat.cast_sum,
    Rat.cast_add, Rat.cast_natCast]

/-- The actual allowed-pair test, performed over rational source data. -/
def retainedRat {n : ℕ} (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (Y : Fin n → Fin n → ℚ) (i g : Fin n) : ℚ :=
  if q g = 0 ∨ 0 < u i g then Y i g else 0

/-- The original zero/positive test cast proof, independent of the market. -/
theorem retainedRat_cast {n : ℕ} (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (Y : Fin n → Fin n → ℚ) (i g : Fin n) :
    (retainedRat u q Y i g : ℝ) = retained (fun a h => (u a h : ℝ))
      (fun h => (q h : ℝ)) (fun a h => (Y a h : ℝ)) i g := by
  classical
  by_cases h : q g = 0 ∨ 0 < u i g
  · have hr : (q g : ℝ) = 0 ∨ 0 < (u i g : ℝ) := by
      rcases h with hq | hu
      · exact Or.inl (by exact_mod_cast hq)
      · exact Or.inr (by exact_mod_cast hu)
    simp [retainedRat, retained, h, hr]
  · have hr : ¬ ((q g : ℝ) = 0 ∨ 0 < (u i g : ℝ)) := by
      intro hr
      apply h
      rcases hr with hq | hu
      · exact Or.inl (by exact_mod_cast hq)
      · exact Or.inr (by exact_mod_cast hu)
    simp [retainedRat, retained, h, hr]

end FairDivision.FE.Hardness.CopyProjection
