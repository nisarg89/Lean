import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch7_7 : matchCheck 7 7 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch7_8 : matchCheck 7 8 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch7_9 : matchCheck 7 9 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch7_10 : matchCheck 7 10 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch7_11 : matchCheck 7 11 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch7_12 : matchCheck 7 12 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch7_13 : matchCheck 7 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch7_14 : matchCheck 7 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch7_15 : matchCheck 7 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch7_16 : matchCheck 7 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch7_17 : matchCheck 7 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch7_18 : matchCheck 7 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch7_19 : matchCheck 7 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch7_20 : matchCheck 7 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup7 : ∀ j : K, 7 ≤ j → matchCheck 7 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (7 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (7 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (7 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (7 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (7 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (7 : K) ≤ (5 : K) from by decide) hj).elim
  · exact ((show ¬ (7 : K) ≤ (6 : K) from by decide) hj).elim
  · exact fastMatch7_7
  · exact fastMatch7_8
  · exact fastMatch7_9
  · exact fastMatch7_10
  · exact fastMatch7_11
  · exact fastMatch7_12
  · exact fastMatch7_13
  · exact fastMatch7_14
  · exact fastMatch7_15
  · exact fastMatch7_16
  · exact fastMatch7_17
  · exact fastMatch7_18
  · exact fastMatch7_19
  · exact fastMatch7_20

end Physical
