import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch3_3 : matchCheck 3 3 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_4 : matchCheck 3 4 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_5 : matchCheck 3 5 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_6 : matchCheck 3 6 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_7 : matchCheck 3 7 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_8 : matchCheck 3 8 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_9 : matchCheck 3 9 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_10 : matchCheck 3 10 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_11 : matchCheck 3 11 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_12 : matchCheck 3 12 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_13 : matchCheck 3 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_14 : matchCheck 3 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_15 : matchCheck 3 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_16 : matchCheck 3 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_17 : matchCheck 3 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_18 : matchCheck 3 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_19 : matchCheck 3 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch3_20 : matchCheck 3 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup3 : ∀ j : K, 3 ≤ j → matchCheck 3 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (3 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (3 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (3 : K) ≤ (2 : K) from by decide) hj).elim
  · exact fastMatch3_3
  · exact fastMatch3_4
  · exact fastMatch3_5
  · exact fastMatch3_6
  · exact fastMatch3_7
  · exact fastMatch3_8
  · exact fastMatch3_9
  · exact fastMatch3_10
  · exact fastMatch3_11
  · exact fastMatch3_12
  · exact fastMatch3_13
  · exact fastMatch3_14
  · exact fastMatch3_15
  · exact fastMatch3_16
  · exact fastMatch3_17
  · exact fastMatch3_18
  · exact fastMatch3_19
  · exact fastMatch3_20

end Physical
