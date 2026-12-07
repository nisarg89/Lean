import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdTargetRoleRevenue
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdTargetRoleCoverage
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRoleMembership
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketSetTransport

/-!
# Actual high-target revenue in Claim 3

The `H_v` group receives positive expenditure only from the upper buyers
at `v` and the wires entering `v`.  The statement below records that exact
finite payment equality in the square restricted-HZ market.  The filtered
role sets retain self-loop wires in the incoming population; their low
payments are accounted separately by the outgoing role at the same vertex.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

noncomputable def highTargetUpperPayersFin (v : Fin n) :
    Finset (Fin (s.marketSize G)) := by
  classical
  exact Finset.univ.filter (fun i =>
    s.buyerRole G ((s.buyerEquivFin G).symm i) = .upper v)

noncomputable def highTargetIncomingPayersFin (v : Fin n) :
    Finset (Fin (s.marketSize G)) := by
  classical
  exact Finset.univ.filter (fun i =>
    ∃ u : Fin n,
      s.buyerRole G ((s.buyerEquivFin G).symm i) = .wire u v)

/-- Exact high-target revenue from its two approved buyer populations. -/
theorem highTarget_revenue_eq_upperAndIncoming
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    (∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g) =
      (∑ i ∈ s.highTargetUpperPayersFin G v,
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g) +
      (∑ i ∈ s.highTargetIncomingPayersFin G v,
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g) := by
  classical
  let U := s.highTargetUpperPayersFin G v
  let I := s.highTargetIncomingPayersFin G v
  have hdisj : Disjoint U I := by
    apply Finset.disjoint_left.mpr
    intro i hiU hiI
    have hU : s.buyerRole G ((s.buyerEquivFin G).symm i) = .upper v := by
      simpa [U, highTargetUpperPayersFin] using hiU
    obtain ⟨u, hI⟩ : ∃ u : Fin n,
        s.buyerRole G ((s.buyerEquivFin G).symm i) = .wire u v := by
      simpa [I, highTargetIncomingPayersFin] using hiI
    rw [hU] at hI
    cases hI
  have hcoverage (i : Fin (s.marketSize G))
      (hiU : i ∉ U) (hiI : i ∉ I) (_ : i ∉ (∅ : Finset _))
      (g : Fin (s.marketSize G))
      (hg : g ∈ s.goodSetFin G hG (s.highGoodSet G v)) :
      s.marketValueFin G hG i g = 0 := by
    by_contra hne
    have hgRole : s.goodRole G ((s.goodEquivFin G hG).symm g) = .high v :=
      (s.mem_highGoodSet_iff_goodRole G v _).mp
        ((s.mem_goodSetFin_iff G hG (s.highGoodSet G v) g).mp hg)
    have hrole := s.highTarget_nonzero_role G v
      ((s.buyerEquivFin G).symm i)
      ((s.goodEquivFin G hG).symm g) hgRole
      (by simpa [marketValueFin] using hne)
    rcases hrole with hrole | ⟨u, hrole⟩
    · apply hiU
      simp [U, highTargetUpperPayersFin, hrole]
    · apply hiI
      simp [I, highTargetIncomingPayersFin]
      exact ⟨u, hrole⟩
  have hraw := hzTargetGroup_revenue_eq_rolePayments ε
    (s.marketValueFin G hG) x p hHZ
    (s.goodSetFin G hG (s.highGoodSet G v)) U I ∅
    hdisj (by simp) hcoverage
  simpa [U, I] using hraw

end ThresholdMarketScale
end FairDivision.FE.Hardness
