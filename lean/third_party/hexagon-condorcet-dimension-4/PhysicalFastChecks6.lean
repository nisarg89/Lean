import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch6_6 : matchCheck 6 6 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_7 : matchCheck 6 7 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_8 : matchCheck 6 8 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_9 : matchCheck 6 9 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_10 : matchCheck 6 10 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_11 : matchCheck 6 11 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_12 : matchCheck 6 12 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_13 : matchCheck 6 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_14 : matchCheck 6 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_15 : matchCheck 6 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_16 : matchCheck 6 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_17 : matchCheck 6 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_18 : matchCheck 6 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_19 : matchCheck 6 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch6_20 : matchCheck 6 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup6 : ∀ j : K, 6 ≤ j → matchCheck 6 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (6 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (6 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (6 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (6 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (6 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (6 : K) ≤ (5 : K) from by decide) hj).elim
  · exact fastMatch6_6
  · exact fastMatch6_7
  · exact fastMatch6_8
  · exact fastMatch6_9
  · exact fastMatch6_10
  · exact fastMatch6_11
  · exact fastMatch6_12
  · exact fastMatch6_13
  · exact fastMatch6_14
  · exact fastMatch6_15
  · exact fastMatch6_16
  · exact fastMatch6_17
  · exact fastMatch6_18
  · exact fastMatch6_19
  · exact fastMatch6_20

end Physical
