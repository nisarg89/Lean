import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch5_5 : matchCheck 5 5 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_6 : matchCheck 5 6 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_7 : matchCheck 5 7 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_8 : matchCheck 5 8 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_9 : matchCheck 5 9 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_10 : matchCheck 5 10 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_11 : matchCheck 5 11 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_12 : matchCheck 5 12 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_13 : matchCheck 5 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_14 : matchCheck 5 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_15 : matchCheck 5 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_16 : matchCheck 5 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_17 : matchCheck 5 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_18 : matchCheck 5 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_19 : matchCheck 5 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch5_20 : matchCheck 5 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup5 : ∀ j : K, 5 ≤ j → matchCheck 5 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (5 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (5 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (5 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (5 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (5 : K) ≤ (4 : K) from by decide) hj).elim
  · exact fastMatch5_5
  · exact fastMatch5_6
  · exact fastMatch5_7
  · exact fastMatch5_8
  · exact fastMatch5_9
  · exact fastMatch5_10
  · exact fastMatch5_11
  · exact fastMatch5_12
  · exact fastMatch5_13
  · exact fastMatch5_14
  · exact fastMatch5_15
  · exact fastMatch5_16
  · exact fastMatch5_17
  · exact fastMatch5_18
  · exact fastMatch5_19
  · exact fastMatch5_20

end Physical
