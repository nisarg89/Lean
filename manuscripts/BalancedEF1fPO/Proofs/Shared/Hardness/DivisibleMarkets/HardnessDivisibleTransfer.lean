import FairDivision.Markets.HyllandZeckhauser.Support.HardnessCommonGain

/-!
# Divisible goods and chores transfer in FE Section 4

These are the mathematical parts of the manuscript's proof of
`thm:divisible-hardness`: shifting a unit-mass matching market to positive
goods or negative chores preserves PO, while multiplicative fairness yields
additive fairness for the source market. The computational hardness theorem
itself is a separate obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Any sufficiently fair PO allocation for the shifted goods is a source
allocation with additive envy at most `2ε` and zero common improvement. -/
theorem divisibleGoods_transfer {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hPO : IsMatchingPO (goodsShift w) x)
    (hfair : GoodsApproxEF ε w x) :
    IsMatchingFractional x ∧ AdditiveEF (2 * ε) w x ∧
      commonGainSup w x = 0 := by
  have hsource : IsMatchingPO w x :=
    (matchingPO_add_const_iff w x 1).mp hPO
  exact ⟨hsource.1,
    additiveEF_of_goodsApproxEF w x ε hε hw hsource.1 hfair,
    commonGainSup_eq_zero_of_matchingPO hA w x hw hsource⟩

/-- In the chores market, utilities are `w-2` and costs are `2-w`. -/
theorem divisibleChores_transfer {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hPO : IsMatchingPO (fun i g => w i g - 2) x)
    (hfair : ChoresApproxEF ε w x) :
    IsMatchingFractional x ∧ AdditiveEF (2 * ε) w x ∧
      commonGainSup w x = 0 := by
  have hsource : IsMatchingPO w x := by
    change IsMatchingPO (fun i g => w i g + (-2)) x at hPO
    exact (matchingPO_add_const_iff w x (-2)).mp hPO
  exact ⟨hsource.1,
    additiveEF_of_choresApproxEF w x ε hε hw hsource.1 hfair,
    commonGainSup_eq_zero_of_matchingPO hA w x hw hsource⟩

end FairDivision.FE.Hardness
