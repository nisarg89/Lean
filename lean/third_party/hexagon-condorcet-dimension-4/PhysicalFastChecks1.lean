import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch1_1 : matchCheck 1 1 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_2 : matchCheck 1 2 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_3 : matchCheck 1 3 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_4 : matchCheck 1 4 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_5 : matchCheck 1 5 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_6 : matchCheck 1 6 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_7 : matchCheck 1 7 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_8 : matchCheck 1 8 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_9 : matchCheck 1 9 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_10 : matchCheck 1 10 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_11 : matchCheck 1 11 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_12 : matchCheck 1 12 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_13 : matchCheck 1 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_14 : matchCheck 1 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_15 : matchCheck 1 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_16 : matchCheck 1 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_17 : matchCheck 1 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_18 : matchCheck 1 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_19 : matchCheck 1 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch1_20 : matchCheck 1 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup1 : ∀ j : K, 1 ≤ j → matchCheck 1 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (1 : K) ≤ (0 : K) from by decide) hj).elim
  · exact fastMatch1_1
  · exact fastMatch1_2
  · exact fastMatch1_3
  · exact fastMatch1_4
  · exact fastMatch1_5
  · exact fastMatch1_6
  · exact fastMatch1_7
  · exact fastMatch1_8
  · exact fastMatch1_9
  · exact fastMatch1_10
  · exact fastMatch1_11
  · exact fastMatch1_12
  · exact fastMatch1_13
  · exact fastMatch1_14
  · exact fastMatch1_15
  · exact fastMatch1_16
  · exact fastMatch1_17
  · exact fastMatch1_18
  · exact fastMatch1_19
  · exact fastMatch1_20

end Physical
