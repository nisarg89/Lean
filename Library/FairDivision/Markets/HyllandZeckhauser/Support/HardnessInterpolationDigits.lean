import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedMarket

/-!
# Two digit coordinates of the manuscript's interpolation rows

The first half of the path raises only source value-one goods; the
second half keeps those goods at one and raises source value-half goods.
These pointwise identities give the precise fixed vectors used by the
spending path argument, independent of any allocation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Indicator of the source's value-one goods. -/
noncomputable def sourceHighDigit (v : ℝ) : ℝ :=
  if v = 1 then 1 else 0

/-- Indicator of the source's value-half goods. -/
noncomputable def sourceMiddleDigit (v : ℝ) : ℝ :=
  if v = 1 / 2 then 1 else 0

/-- In the first stage only high-good coordinates vary. -/
theorem interpolationValue_firstDigit (T : ℕ)
    (r : Fin (2 * T - 1)) (v : ℝ) (hr : r.val < T) :
    interpolationValue T r v =
      interpolationLevel T r * sourceHighDigit v := by
  by_cases hv : v = 1 <;>
    simp [interpolationValue, sourceHighDigit, hr, hv]

/-- In the second stage high-good coordinates are fixed at one and
only middle-good coordinates vary. -/
theorem interpolationValue_secondDigit (T : ℕ)
    (r : Fin (2 * T - 1)) (v : ℝ) (hr : T ≤ r.val) :
    interpolationValue T r v =
      sourceHighDigit v + interpolationLevel T r * sourceMiddleDigit v := by
  have hphase : ¬ r.val < T := Nat.not_lt.mpr hr
  by_cases hv : v = 1
  · subst v
    simp [interpolationValue, sourceHighDigit, sourceMiddleDigit, hphase]
  · by_cases hm : v = 1 / 2 <;>
      simp [interpolationValue, sourceHighDigit, sourceMiddleDigit,
        hphase, hv, hm]

/-- The two digit coordinates reconstruct every source utility in the
three-valued restricted-HZ class. -/
theorem sourceValue_eq_digits (v : ℝ)
    (hv : v = 0 ∨ v = 1 / 2 ∨ v = 1) :
    v = sourceHighDigit v + (1 / 2 : ℝ) * sourceMiddleDigit v := by
  rcases hv with h | h | h <;> subst v <;>
    norm_num [sourceHighDigit, sourceMiddleDigit]

end FairDivision.FE.Hardness
