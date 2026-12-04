import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch13_13 : matchCheck 13 13 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch13_14 : matchCheck 13 14 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch13_15 : matchCheck 13 15 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch13_16 : matchCheck 13 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch13_17 : matchCheck 13 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch13_18 : matchCheck 13 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch13_19 : matchCheck 13 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch13_20 : matchCheck 13 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup13 : ∀ j : K, 13 ≤ j → matchCheck 13 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (13 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (13 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (13 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (13 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (13 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (13 : K) ≤ (5 : K) from by decide) hj).elim
  · exact ((show ¬ (13 : K) ≤ (6 : K) from by decide) hj).elim
  · exact ((show ¬ (13 : K) ≤ (7 : K) from by decide) hj).elim
  · exact ((show ¬ (13 : K) ≤ (8 : K) from by decide) hj).elim
  · exact ((show ¬ (13 : K) ≤ (9 : K) from by decide) hj).elim
  · exact ((show ¬ (13 : K) ≤ (10 : K) from by decide) hj).elim
  · exact ((show ¬ (13 : K) ≤ (11 : K) from by decide) hj).elim
  · exact ((show ¬ (13 : K) ≤ (12 : K) from by decide) hj).elim
  · exact fastMatch13_13
  · exact fastMatch13_14
  · exact fastMatch13_15
  · exact fastMatch13_16
  · exact fastMatch13_17
  · exact fastMatch13_18
  · exact fastMatch13_19
  · exact fastMatch13_20

end Physical
