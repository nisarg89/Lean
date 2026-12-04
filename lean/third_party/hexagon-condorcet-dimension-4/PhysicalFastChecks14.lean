import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch14_14 : matchCheck 14 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch14_15 : matchCheck 14 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch14_16 : matchCheck 14 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch14_17 : matchCheck 14 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch14_18 : matchCheck 14 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch14_19 : matchCheck 14 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch14_20 : matchCheck 14 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup14 : ∀ j : K, 14 ≤ j → matchCheck 14 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (14 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (14 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (14 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (14 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (14 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (14 : K) ≤ (5 : K) from by decide) hj).elim
  · exact ((show ¬ (14 : K) ≤ (6 : K) from by decide) hj).elim
  · exact ((show ¬ (14 : K) ≤ (7 : K) from by decide) hj).elim
  · exact ((show ¬ (14 : K) ≤ (8 : K) from by decide) hj).elim
  · exact ((show ¬ (14 : K) ≤ (9 : K) from by decide) hj).elim
  · exact ((show ¬ (14 : K) ≤ (10 : K) from by decide) hj).elim
  · exact ((show ¬ (14 : K) ≤ (11 : K) from by decide) hj).elim
  · exact ((show ¬ (14 : K) ≤ (12 : K) from by decide) hj).elim
  · exact ((show ¬ (14 : K) ≤ (13 : K) from by decide) hj).elim
  · exact fastMatch14_14
  · exact fastMatch14_15
  · exact fastMatch14_16
  · exact fastMatch14_17
  · exact fastMatch14_18
  · exact fastMatch14_19
  · exact fastMatch14_20

end Physical
