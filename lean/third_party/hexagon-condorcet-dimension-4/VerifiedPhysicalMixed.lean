import PhysicalBound
import PhysicalFastChecks0
import PhysicalFastChecks1
import PhysicalFastChecks2
import PhysicalFastChecks3
import PhysicalFastChecks4
import PhysicalFastChecks5
import PhysicalFastChecks6
import PhysicalFastChecks7
import PhysicalFastChecks8
import PhysicalFastChecks9
import PhysicalFastChecks10
import PhysicalFastChecks11
import PhysicalFastChecks12
import PhysicalFastChecks13
import PhysicalFastChecks14
import PhysicalFastChecks15
import PhysicalFastChecks16
import PhysicalFastChecks17
import PhysicalFastChecks18
import PhysicalFastChecks19
import PhysicalFastChecks20

namespace Physical

theorem every_literal_state_verified : ∀ i j : K, i ≤ j → matchCheck i j := by
  intro i
  fin_cases i
  · exact matchFastGroup0
  · exact matchFastGroup1
  · exact matchFastGroup2
  · exact matchFastGroup3
  · exact matchFastGroup4
  · exact matchFastGroup5
  · exact matchFastGroup6
  · exact matchFastGroup7
  · exact matchFastGroup8
  · exact matchFastGroup9
  · exact matchFastGroup10
  · exact matchFastGroup11
  · exact matchFastGroup12
  · exact matchFastGroup13
  · exact matchFastGroup14
  · exact matchFastGroup15
  · exact matchFastGroup16
  · exact matchFastGroup17
  · exact matchFastGroup18
  · exact matchFastGroup19
  · exact matchFastGroup20

theorem pair_opposition_verified :
    (PairBound.numerator : ℝ) / PairBound.denominator ≤ ElectionLift.A₂ :=
  pair_opposition_of_matches every_literal_state_verified

end Physical
