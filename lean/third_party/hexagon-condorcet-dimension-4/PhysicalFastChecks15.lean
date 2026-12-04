import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch15_15 : matchCheck 15 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch15_16 : matchCheck 15 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch15_17 : matchCheck 15 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch15_18 : matchCheck 15 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch15_19 : matchCheck 15 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch15_20 : matchCheck 15 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup15 : ∀ j : K, 15 ≤ j → matchCheck 15 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (15 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (5 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (6 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (7 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (8 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (9 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (10 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (11 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (12 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (13 : K) from by decide) hj).elim
  · exact ((show ¬ (15 : K) ≤ (14 : K) from by decide) hj).elim
  · exact fastMatch15_15
  · exact fastMatch15_16
  · exact fastMatch15_17
  · exact fastMatch15_18
  · exact fastMatch15_19
  · exact fastMatch15_20

end Physical
