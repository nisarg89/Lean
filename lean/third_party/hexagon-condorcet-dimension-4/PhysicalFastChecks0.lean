import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch0_0 : matchCheck 0 0 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_1 : matchCheck 0 1 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_2 : matchCheck 0 2 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_3 : matchCheck 0 3 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_4 : matchCheck 0 4 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_5 : matchCheck 0 5 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_6 : matchCheck 0 6 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_7 : matchCheck 0 7 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_8 : matchCheck 0 8 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_9 : matchCheck 0 9 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_10 : matchCheck 0 10 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_11 : matchCheck 0 11 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_12 : matchCheck 0 12 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_13 : matchCheck 0 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_14 : matchCheck 0 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_15 : matchCheck 0 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_16 : matchCheck 0 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_17 : matchCheck 0 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_18 : matchCheck 0 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_19 : matchCheck 0 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch0_20 : matchCheck 0 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup0 : ∀ j : K, 0 ≤ j → matchCheck 0 j := by
  intro j hj
  fin_cases j
  · exact fastMatch0_0
  · exact fastMatch0_1
  · exact fastMatch0_2
  · exact fastMatch0_3
  · exact fastMatch0_4
  · exact fastMatch0_5
  · exact fastMatch0_6
  · exact fastMatch0_7
  · exact fastMatch0_8
  · exact fastMatch0_9
  · exact fastMatch0_10
  · exact fastMatch0_11
  · exact fastMatch0_12
  · exact fastMatch0_13
  · exact fastMatch0_14
  · exact fastMatch0_15
  · exact fastMatch0_16
  · exact fastMatch0_17
  · exact fastMatch0_18
  · exact fastMatch0_19
  · exact fastMatch0_20

end Physical
