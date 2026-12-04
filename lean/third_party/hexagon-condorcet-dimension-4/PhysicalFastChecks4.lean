import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch4_4 : matchCheck 4 4 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_5 : matchCheck 4 5 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_6 : matchCheck 4 6 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_7 : matchCheck 4 7 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_8 : matchCheck 4 8 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_9 : matchCheck 4 9 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_10 : matchCheck 4 10 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_11 : matchCheck 4 11 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_12 : matchCheck 4 12 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_13 : matchCheck 4 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_14 : matchCheck 4 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_15 : matchCheck 4 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_16 : matchCheck 4 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_17 : matchCheck 4 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_18 : matchCheck 4 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_19 : matchCheck 4 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch4_20 : matchCheck 4 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup4 : ∀ j : K, 4 ≤ j → matchCheck 4 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (4 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (4 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (4 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (4 : K) ≤ (3 : K) from by decide) hj).elim
  · exact fastMatch4_4
  · exact fastMatch4_5
  · exact fastMatch4_6
  · exact fastMatch4_7
  · exact fastMatch4_8
  · exact fastMatch4_9
  · exact fastMatch4_10
  · exact fastMatch4_11
  · exact fastMatch4_12
  · exact fastMatch4_13
  · exact fastMatch4_14
  · exact fastMatch4_15
  · exact fastMatch4_16
  · exact fastMatch4_17
  · exact fastMatch4_18
  · exact fastMatch4_19
  · exact fastMatch4_20

end Physical
