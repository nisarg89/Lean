import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowMiddleTargetRevenue
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdTargetAccountError

/-!
# Concrete target-account partition in the threshold HZ market

Claim 3 needs the revenue of the three target-good groups split by the
buyers that value them. The earlier separate low, middle, and high
restricted-HZ revenue theorems already establish those role lists. This
module combines them into the exact `R = lower + upper + floor + wire`
account used by the residual proof. It does not assume the account identity.

The only subsequent analytic inputs are the lower-link budget error and
the actual-to-ideal wire payment error; those are kept separate here.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

noncomputable def targetPaymentFin (I J : Finset (Fin (s.marketSize G)))
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ g ∈ J, p g * x i g

/-- Actual revenue of the three target-good groups at `v`. -/
noncomputable def targetRevenueFin (hG : G.IsAdmissible) (v : Fin n)
    (p : Fin (s.marketSize G) → ℝ) : ℝ :=
  (∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g) +
  (∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g) +
  (∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g)

/-- Lower links pay on low and middle goods. -/
noncomputable def targetLowerPaymentFin (hG : G.IsAdmissible)
    (v : Fin n)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ) : ℝ :=
  s.targetPaymentFin G
    (s.targetRolePayersFin G (fun r => r = .lower v))
    (s.goodSetFin G hG (s.lowGoodSet G v)) x p +
  s.targetPaymentFin G
    (s.targetRolePayersFin G (fun r => r = .lower v))
    (s.goodSetFin G hG (s.middleGoodSet G v)) x p

/-- Upper buyers pay on middle and high goods. -/
noncomputable def targetUpperPaymentFin (hG : G.IsAdmissible)
    (v : Fin n)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ) : ℝ :=
  s.targetPaymentFin G
    (s.targetRolePayersFin G (fun r => r = .upper v))
    (s.goodSetFin G hG (s.middleGoodSet G v)) x p +
  s.targetPaymentFin G
    (s.highTargetUpperPayersFin G v)
    (s.goodSetFin G hG (s.highGoodSet G v)) x p

/-- Floor buyers pay on low and middle goods. -/
noncomputable def targetFloorPaymentFin (hG : G.IsAdmissible)
    (v : Fin n)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ) : ℝ :=
  s.targetPaymentFin G
    (s.targetRolePayersFin G (fun r => r = .floor v))
    (s.goodSetFin G hG (s.lowGoodSet G v)) x p +
  s.targetPaymentFin G
    (s.targetRolePayersFin G (fun r => r = .floor v))
    (s.goodSetFin G hG (s.middleGoodSet G v)) x p

/-- Wires leaving `v` pay on low goods; wires entering `v` pay on high
goods. A self-loop contributes once to each of these distinct payments. -/
noncomputable def targetWirePaymentFin (hG : G.IsAdmissible)
    (v : Fin n)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ) : ℝ :=
  s.targetPaymentFin G
    (s.targetRolePayersFin G (fun r => ∃ w : Fin n, r = .wire v w))
    (s.goodSetFin G hG (s.lowGoodSet G v)) x p +
  s.targetPaymentFin G
    (s.highTargetIncomingPayersFin G v)
    (s.goodSetFin G hG (s.highGoodSet G v)) x p

/-- Exact Claim-3 target revenue from the actual restricted-HZ matching,
with the role coverage proved upstream from the literal market table. -/
theorem targetRevenueFin_eq_rolePayments
    (hG : G.IsAdmissible) (v : Fin n) (ε : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    s.targetRevenueFin G hG v p =
      s.targetLowerPaymentFin G hG v x p +
      s.targetUpperPaymentFin G hG v x p +
      s.targetFloorPaymentFin G hG v x p +
      s.targetWirePaymentFin G hG v x p := by
  have hlo := s.lowTarget_revenue_eq_rolePayments G hG v ε x p hHZ
  have hmid := s.middleTarget_revenue_eq_rolePayments G hG v ε x p hHZ
  have hhi := s.highTarget_revenue_eq_upperAndIncoming G hG v ε x p hHZ
  dsimp [targetRevenueFin, targetLowerPaymentFin,
    targetUpperPaymentFin, targetFloorPaymentFin, targetWirePaymentFin,
    targetPaymentFin]
  rw [hlo, hmid, hhi]
  ring

/-- The generic Claim-3 account error now has its exact role-partition
premise discharged by the actual restricted-HZ market. -/
theorem targetAccountFin_error_of_paymentErrors
    (hG : G.IsAdmissible) (v : Fin n) (ε : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (b c idealWire lowerError wireError : ℝ)
    (hlower : |s.targetLowerPaymentFin G hG v x p - b| ≤ lowerError)
    (hwire : |s.targetWirePaymentFin G hG v x p - idealWire| ≤ wireError) :
    |(s.targetRevenueFin G hG v p - b - c - idealWire) -
      (s.targetFloorPaymentFin G hG v x p +
        (s.targetUpperPaymentFin G hG v x p - c))| ≤
      lowerError + wireError := by
  exact targetAccount_error_of_rolePayments
    (s.targetRevenueFin G hG v p)
    (s.targetLowerPaymentFin G hG v x p)
    (s.targetUpperPaymentFin G hG v x p)
    (s.targetFloorPaymentFin G hG v x p)
    (s.targetWirePaymentFin G hG v x p)
    idealWire b c lowerError wireError
    (s.targetRevenueFin_eq_rolePayments G hG v ε x p hHZ)
    hlower hwire

end ThresholdMarketScale
end FairDivision.FE.Hardness
