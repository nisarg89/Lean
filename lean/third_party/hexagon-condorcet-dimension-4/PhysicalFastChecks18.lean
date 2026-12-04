import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch18_18 : matchCheck 18 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch18_19 : matchCheck 18 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch18_20 : matchCheck 18 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup18 : ∀ j : K, 18 ≤ j → matchCheck 18 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (18 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (5 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (6 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (7 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (8 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (9 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (10 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (11 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (12 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (13 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (14 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (15 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (16 : K) from by decide) hj).elim
  · exact ((show ¬ (18 : K) ≤ (17 : K) from by decide) hj).elim
  · exact fastMatch18_18
  · exact fastMatch18_19
  · exact fastMatch18_20

end Physical
