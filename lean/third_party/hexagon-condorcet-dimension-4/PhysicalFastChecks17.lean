import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch17_17 : matchCheck 17 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch17_18 : matchCheck 17 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch17_19 : matchCheck 17 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch17_20 : matchCheck 17 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup17 : ∀ j : K, 17 ≤ j → matchCheck 17 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (17 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (5 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (6 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (7 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (8 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (9 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (10 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (11 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (12 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (13 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (14 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (15 : K) from by decide) hj).elim
  · exact ((show ¬ (17 : K) ≤ (16 : K) from by decide) hj).elim
  · exact fastMatch17_17
  · exact fastMatch17_18
  · exact fastMatch17_19
  · exact fastMatch17_20

end Physical
