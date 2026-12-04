import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch8_8 : matchCheck 8 8 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch8_9 : matchCheck 8 9 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch8_10 : matchCheck 8 10 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch8_11 : matchCheck 8 11 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch8_12 : matchCheck 8 12 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch8_13 : matchCheck 8 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch8_14 : matchCheck 8 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch8_15 : matchCheck 8 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch8_16 : matchCheck 8 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch8_17 : matchCheck 8 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch8_18 : matchCheck 8 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch8_19 : matchCheck 8 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch8_20 : matchCheck 8 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup8 : ∀ j : K, 8 ≤ j → matchCheck 8 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (8 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (8 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (8 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (8 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (8 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (8 : K) ≤ (5 : K) from by decide) hj).elim
  · exact ((show ¬ (8 : K) ≤ (6 : K) from by decide) hj).elim
  · exact ((show ¬ (8 : K) ≤ (7 : K) from by decide) hj).elim
  · exact fastMatch8_8
  · exact fastMatch8_9
  · exact fastMatch8_10
  · exact fastMatch8_11
  · exact fastMatch8_12
  · exact fastMatch8_13
  · exact fastMatch8_14
  · exact fastMatch8_15
  · exact fastMatch8_16
  · exact fastMatch8_17
  · exact fastMatch8_18
  · exact fastMatch8_19
  · exact fastMatch8_20

end Physical
