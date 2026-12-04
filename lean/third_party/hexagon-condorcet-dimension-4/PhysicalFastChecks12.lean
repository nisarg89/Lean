import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch12_12 : matchCheck 12 12 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch12_13 : matchCheck 12 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch12_14 : matchCheck 12 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch12_15 : matchCheck 12 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch12_16 : matchCheck 12 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch12_17 : matchCheck 12 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch12_18 : matchCheck 12 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch12_19 : matchCheck 12 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch12_20 : matchCheck 12 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup12 : ∀ j : K, 12 ≤ j → matchCheck 12 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (12 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (12 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (12 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (12 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (12 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (12 : K) ≤ (5 : K) from by decide) hj).elim
  · exact ((show ¬ (12 : K) ≤ (6 : K) from by decide) hj).elim
  · exact ((show ¬ (12 : K) ≤ (7 : K) from by decide) hj).elim
  · exact ((show ¬ (12 : K) ≤ (8 : K) from by decide) hj).elim
  · exact ((show ¬ (12 : K) ≤ (9 : K) from by decide) hj).elim
  · exact ((show ¬ (12 : K) ≤ (10 : K) from by decide) hj).elim
  · exact ((show ¬ (12 : K) ≤ (11 : K) from by decide) hj).elim
  · exact fastMatch12_12
  · exact fastMatch12_13
  · exact fastMatch12_14
  · exact fastMatch12_15
  · exact fastMatch12_16
  · exact fastMatch12_17
  · exact fastMatch12_18
  · exact fastMatch12_19
  · exact fastMatch12_20

end Physical
