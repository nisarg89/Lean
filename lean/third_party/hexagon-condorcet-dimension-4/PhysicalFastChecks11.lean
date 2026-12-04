import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch11_11 : matchCheck 11 11 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch11_12 : matchCheck 11 12 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch11_13 : matchCheck 11 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch11_14 : matchCheck 11 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch11_15 : matchCheck 11 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch11_16 : matchCheck 11 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch11_17 : matchCheck 11 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch11_18 : matchCheck 11 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch11_19 : matchCheck 11 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch11_20 : matchCheck 11 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup11 : ∀ j : K, 11 ≤ j → matchCheck 11 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (11 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (11 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (11 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (11 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (11 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (11 : K) ≤ (5 : K) from by decide) hj).elim
  · exact ((show ¬ (11 : K) ≤ (6 : K) from by decide) hj).elim
  · exact ((show ¬ (11 : K) ≤ (7 : K) from by decide) hj).elim
  · exact ((show ¬ (11 : K) ≤ (8 : K) from by decide) hj).elim
  · exact ((show ¬ (11 : K) ≤ (9 : K) from by decide) hj).elim
  · exact ((show ¬ (11 : K) ≤ (10 : K) from by decide) hj).elim
  · exact fastMatch11_11
  · exact fastMatch11_12
  · exact fastMatch11_13
  · exact fastMatch11_14
  · exact fastMatch11_15
  · exact fastMatch11_16
  · exact fastMatch11_17
  · exact fastMatch11_18
  · exact fastMatch11_19
  · exact fastMatch11_20

end Physical
