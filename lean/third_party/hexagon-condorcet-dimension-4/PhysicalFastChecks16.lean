import FastPhysicalChunks
import Mathlib.Tactic.FinCases

namespace Physical

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem fastMatch16_16 : matchCheck 16 16 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch16_17 : matchCheck 16 17 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch16_18 : matchCheck 16 18 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch16_19 : matchCheck 16 19 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

private theorem fastMatch16_20 : matchCheck 16 20 := by
  apply matchCheck_of_fastChunks
  · decide +kernel
  · intro c
    fin_cases c <;> decide +kernel

theorem matchFastGroup16 : ∀ j : K, 16 ≤ j → matchCheck 16 j := by
  intro j hj
  fin_cases j
  · exact ((show ¬ (16 : K) ≤ (0 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (1 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (2 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (3 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (4 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (5 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (6 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (7 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (8 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (9 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (10 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (11 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (12 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (13 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (14 : K) from by decide) hj).elim
  · exact ((show ¬ (16 : K) ≤ (15 : K) from by decide) hj).elim
  · exact fastMatch16_16
  · exact fastMatch16_17
  · exact fastMatch16_18
  · exact fastMatch16_19
  · exact fastMatch16_20

end Physical
