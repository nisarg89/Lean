import FairDivision.Markets.HyllandZeckhauser.Support.HardnessShiftFairness

/-!
# Quantitative fairness arithmetic for FE replication

These are the numerical estimates in the manuscript's transfer from an
approximately fair exact-quota copied allocation to additive envy in the
source matching market. The combinatorial witness extraction is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Removing one good of value at most two leaves source envy at most
`2 ε Q + 2` before aggregation. -/
theorem goodsEF1_source_envy_bound
    (own other Q ε : ℝ) (hε : 0 ≤ ε) (hown : own ≤ Q)
    (hfair : other + Q - 2 ≤ (1 + ε) * (own + Q)) :
    other - own ≤ 2 * ε * Q + 2 := by
  have hmargin : 0 ≤ ε * (Q - own) :=
    mul_nonneg hε (sub_nonneg.mpr hown)
  nlinarith

/-- Removing one chore of cost at most two gives the same source envy bound. -/
theorem choresEF1_source_envy_bound
    (own other Q ε : ℝ) (hε : 0 ≤ ε) (hother : 0 ≤ other)
    (hfair : (2 * Q - own) - 2 ≤
      (1 + ε) * (2 * Q - other)) :
    other - own ≤ 2 * ε * Q + 2 := by
  have hmargin : 0 ≤ ε * other := mul_nonneg hε hother
  nlinarith

/-- A witnessing exchange in the goods case yields the same source envy
bound. Here `d` is the increase in the envier's bundle value; the post-swap
own bundle still has `Q` goods, each worth at most two. -/
theorem goodsSwap_source_envy_bound
    (own other Q ε d : ℝ) (hε : 0 ≤ ε) (hd : d ≤ 1)
    (hpost : own + Q + d ≤ 2 * Q)
    (hfair : other + Q - d ≤
      (1 + ε) * (own + Q + d)) :
    other - own ≤ 2 * ε * Q + 2 := by
  have hmargin : 0 ≤ ε * (2 * Q - (own + Q + d)) :=
    mul_nonneg hε (sub_nonneg.mpr hpost)
  nlinarith

/-- A witnessing exchange in the chores case gives the matching source
envy bound. Here `d` is the fall in the envier's own cost and the post-swap
target bundle has cost at most `2Q`. -/
theorem choresSwap_source_envy_bound
    (own other Q ε d : ℝ) (hε : 0 ≤ ε) (hd : d ≤ 1)
    (hpost : 2 * Q - other + d ≤ 2 * Q)
    (hfair : 2 * Q - own - d ≤
      (1 + ε) * (2 * Q - other + d)) :
    other - own ≤ 2 * ε * Q + 2 := by
  have hmargin : 0 ≤ ε * (2 * Q - (2 * Q - other + d)) :=
    mul_nonneg hε (sub_nonneg.mpr hpost)
  nlinarith

end FairDivision.FE.Hardness
