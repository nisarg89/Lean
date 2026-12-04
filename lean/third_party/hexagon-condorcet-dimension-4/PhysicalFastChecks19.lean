import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch19_19 : matchCheck 19 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch19_20 : matchCheck 19 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup19 : ∀ j : K, 19 ≤ j → matchCheck 19 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (19 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (5 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (6 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (7 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (8 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (9 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (10 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (11 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (12 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (13 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (14 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (15 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (16 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (17 : K) from by decide) hj).elim
  · exact ((show ¬ (19 : K) ≤ (18 : K) from by decide) hj).elim
  · exact fastMatch19_19
  · exact fastMatch19_20

end Physical
