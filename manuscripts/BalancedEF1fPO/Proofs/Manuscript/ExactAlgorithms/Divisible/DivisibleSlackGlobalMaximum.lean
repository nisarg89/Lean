import FairDivision.Markets.FiniteAllocations.DivisibleBudgetDemand
import Mathlib.Topology.Order.DenselyOrdered

/-!
# A strictly affordable utility maximizer is globally optimal

If a utility-maximizing bundle leaves budget slack, it maximizes utility over
the entire at-most-mass consumption polytope. Otherwise a short segment toward
a better bundle would remain affordable and improve utility. This elementary
convexity fact is the key to the closed-graph proof for cheapest demand.
-/

set_option autoImplicit false

open scoped Topology

namespace FairDivision.FE

/-- Strict budget slack upgrades constrained utility optimality to optimality
over the entire at-most-mass row polytope. -/
theorem divisible_slack_maximizer_global {m : ℕ} {q budget : ℝ}
    (v p y : Fin m → ℝ)
    (hy : y ∈ divisibleBudgetDemand m q budget v p)
    (hslack : divisibleBundleCost p y < budget) :
    ∀ w ∈ divisibleAtMostRow m q,
      divisibleBundleUtility v w ≤ divisibleBundleUtility v y := by
  intro w hw
  by_contra hnot
  have hbetter : divisibleBundleUtility v y < divisibleBundleUtility v w :=
    lt_of_not_ge hnot
  let mix : ℝ → (Fin m → ℝ) := fun t => (1 - t) • y + t • w
  have hmix_cont : Continuous mix :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hcost_cont : Continuous (fun t => divisibleBundleCost p (mix t)) :=
    (divisibleBundleCost_continuous p).comp hmix_cont
  have hcost0 : divisibleBundleCost p (mix 0) < budget := by
    simpa [mix] using hslack
  have hcost_event : ∀ᶠ t in 𝓝 (0 : ℝ),
      divisibleBundleCost p (mix t) < budget :=
    hcost_cont.continuousAt.tendsto.eventually_lt_const hcost0
  have hsmall : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), t < 1 :=
    eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t :=
    eventually_mem_nhdsWithin
  obtain ⟨t, ⟨htbudget, ht1⟩, ht0⟩ :=
    ((hcost_event.filter_mono nhdsWithin_le_nhds).and
      (hsmall.filter_mono nhdsWithin_le_nhds) |>.and hpositive).exists
  have htleft : 0 ≤ 1 - t := by linarith
  have hmixrow : mix t ∈ divisibleAtMostRow m q := by
    exact (divisibleAtMostRow_convex m q) hy.1.1 hw htleft ht0.le
      (by ring)
  have hmixbudget : mix t ∈ divisibleBudgetRow m q budget p :=
    ⟨hmixrow, htbudget.le⟩
  have hopt : divisibleBundleUtility v (mix t) ≤
      divisibleBundleUtility v y := hy.2 hmixbudget
  have hlinear : divisibleBundleUtility v (mix t) =
      (1 - t) * divisibleBundleUtility v y +
        t * divisibleBundleUtility v w := by
    simp [mix, map_add, map_smul, smul_eq_mul]
  rw [hlinear] at hopt
  nlinarith [mul_pos ht0 (sub_pos.mpr hbetter)]

end FairDivision.FE
