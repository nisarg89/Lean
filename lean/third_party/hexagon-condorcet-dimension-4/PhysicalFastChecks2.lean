import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch2_2 : matchCheck 2 2 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_3 : matchCheck 2 3 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_4 : matchCheck 2 4 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_5 : matchCheck 2 5 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_6 : matchCheck 2 6 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_7 : matchCheck 2 7 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_8 : matchCheck 2 8 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_9 : matchCheck 2 9 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_10 : matchCheck 2 10 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_11 : matchCheck 2 11 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_12 : matchCheck 2 12 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_13 : matchCheck 2 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_14 : matchCheck 2 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_15 : matchCheck 2 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_16 : matchCheck 2 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_17 : matchCheck 2 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_18 : matchCheck 2 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_19 : matchCheck 2 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch2_20 : matchCheck 2 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup2 : ∀ j : K, 2 ≤ j → matchCheck 2 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (2 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (2 : K) ≤ (1 : K) from by decide) hj).elim
  · exact fastMatch2_2
  · exact fastMatch2_3
  · exact fastMatch2_4
  · exact fastMatch2_5
  · exact fastMatch2_6
  · exact fastMatch2_7
  · exact fastMatch2_8
  · exact fastMatch2_9
  · exact fastMatch2_10
  · exact fastMatch2_11
  · exact fastMatch2_12
  · exact fastMatch2_13
  · exact fastMatch2_14
  · exact fastMatch2_15
  · exact fastMatch2_16
  · exact fastMatch2_17
  · exact fastMatch2_18
  · exact fastMatch2_19
  · exact fastMatch2_20

end Physical
