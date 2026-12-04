import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch9_9 : matchCheck 9 9 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch9_10 : matchCheck 9 10 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch9_11 : matchCheck 9 11 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch9_12 : matchCheck 9 12 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch9_13 : matchCheck 9 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch9_14 : matchCheck 9 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch9_15 : matchCheck 9 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch9_16 : matchCheck 9 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch9_17 : matchCheck 9 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch9_18 : matchCheck 9 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch9_19 : matchCheck 9 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch9_20 : matchCheck 9 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup9 : ∀ j : K, 9 ≤ j → matchCheck 9 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (9 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (9 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (9 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (9 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (9 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (9 : K) ≤ (5 : K) from by decide) hj).elim
  · exact ((show ¬ (9 : K) ≤ (6 : K) from by decide) hj).elim
  · exact ((show ¬ (9 : K) ≤ (7 : K) from by decide) hj).elim
  · exact ((show ¬ (9 : K) ≤ (8 : K) from by decide) hj).elim
  · exact fastMatch9_9
  · exact fastMatch9_10
  · exact fastMatch9_11
  · exact fastMatch9_12
  · exact fastMatch9_13
  · exact fastMatch9_14
  · exact fastMatch9_15
  · exact fastMatch9_16
  · exact fastMatch9_17
  · exact fastMatch9_18
  · exact fastMatch9_19
  · exact fastMatch9_20

end Physical
