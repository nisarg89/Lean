import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch10_10 : matchCheck 10 10 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch10_11 : matchCheck 10 11 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch10_12 : matchCheck 10 12 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch10_13 : matchCheck 10 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch10_14 : matchCheck 10 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch10_15 : matchCheck 10 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch10_16 : matchCheck 10 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch10_17 : matchCheck 10 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch10_18 : matchCheck 10 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch10_19 : matchCheck 10 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch10_20 : matchCheck 10 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup10 : ∀ j : K, 10 ≤ j → matchCheck 10 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (10 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (10 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (10 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (10 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (10 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (10 : K) ≤ (5 : K) from by decide) hj).elim
  · exact ((show ¬ (10 : K) ≤ (6 : K) from by decide) hj).elim
  · exact ((show ¬ (10 : K) ≤ (7 : K) from by decide) hj).elim
  · exact ((show ¬ (10 : K) ≤ (8 : K) from by decide) hj).elim
  · exact ((show ¬ (10 : K) ≤ (9 : K) from by decide) hj).elim
  · exact fastMatch10_10
  · exact fastMatch10_11
  · exact fastMatch10_12
  · exact fastMatch10_13
  · exact fastMatch10_14
  · exact fastMatch10_15
  · exact fastMatch10_16
  · exact fastMatch10_17
  · exact fastMatch10_18
  · exact fastMatch10_19
  · exact fastMatch10_20

end Physical
