import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdTargetRoleRevenue
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdTargetAccountSwitch

/-!
# Actual-to-ideal target account in Claim 3

After target-good clearing and approved-role coverage, actual target
revenue is the sum of lower-link, upper-buyer, floor-buyer, and incident-wire
payments.  Only lower-link budget error and actual-to-ideal wire error then
remain in `Φ = W+(V-c)+error`.  The previous group-revenue lemma supplies
the finite clearing tool; a market-specific role partition is still needed
to prove the accounting identity passed here.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The exact `O(K²ε+ζ)` account target reduces to two explicit payment
errors once the actual target revenue has been partitioned by buyer role. -/
theorem targetAccount_error_of_rolePayments
    (R lowerSpent upperSpent floorSpent actualWireSpent idealWireSpent
      b c lowerError wireError : ℝ)
    (hroles : R = lowerSpent + upperSpent + floorSpent + actualWireSpent)
    (hlower : |lowerSpent - b| ≤ lowerError)
    (hwire : |actualWireSpent - idealWireSpent| ≤ wireError) :
    |(R - b - c - idealWireSpent) -
        (floorSpent + (upperSpent - c))| ≤
      lowerError + wireError := by
  calc
    |(R - b - c - idealWireSpent) -
        (floorSpent + (upperSpent - c))| =
        |(lowerSpent - b) + (actualWireSpent - idealWireSpent)| := by
          rw [hroles]
          ring
    _ ≤ |lowerSpent - b| + |actualWireSpent - idealWireSpent| :=
      abs_add_le _ _
    _ ≤ lowerError + wireError := add_le_add hlower hwire

end FairDivision.FE.Hardness
