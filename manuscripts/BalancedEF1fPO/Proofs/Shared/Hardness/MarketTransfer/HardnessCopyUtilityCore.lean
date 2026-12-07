import FairDivision.Definitions

/-! # Shared original-copy utility averaging with an explicit universal value -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The existing original-copy averaging argument, with the universal-good
value exposed. Both market facades supply their actual utility decomposition. -/
theorem originalCopy_averageUtility_le {k : ℕ} (hk : 0 < k)
    (own original universalMass : Fin k → ℝ) (universalValue massBound retained : ℝ)
    (hUniversalValue : 0 ≤ universalValue)
    (hDecomp : ∀ a, own a = original a + universalValue * universalMass a)
    (hOriginal : (∑ a, original a) / (k : ℝ) ≤ retained)
    (hMass : ∀ a, universalMass a ≤ massBound) :
    (∑ a, own a) / (k : ℝ) ≤ retained + universalValue * massBound := by
  have hkReal : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hSum : (∑ a, own a) = (∑ a, original a) + universalValue * (∑ a, universalMass a) := by
    simp_rw [hDecomp]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hMassSum : (∑ a, universalMass a) ≤ (k : ℝ) * massBound := by
    calc
      _ ≤ ∑ _a : Fin k, massBound := Finset.sum_le_sum (fun a _ => hMass a)
      _ = _ := by simp
  have hMassAverage : (∑ a, universalMass a) / (k : ℝ) ≤ massBound :=
    (div_le_iff₀ hkReal).mpr (by simpa only [mul_comm] using hMassSum)
  have hUniversal := mul_le_mul_of_nonneg_left hMassAverage hUniversalValue
  rw [hSum, add_div]
  have hIdentity : (universalValue * (∑ a, universalMass a)) / (k : ℝ) =
      universalValue * ((∑ a, universalMass a) / (k : ℝ)) := by ring
  rw [hIdentity]
  linarith

end FairDivision.FE.Hardness
