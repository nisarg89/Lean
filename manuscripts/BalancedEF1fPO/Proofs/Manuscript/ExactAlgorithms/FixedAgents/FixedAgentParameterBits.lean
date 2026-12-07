import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentRationalParameters
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormGramBits

/-!
# Binary length of the fixed-agent Gram parameter

The explicit perturbation radius uses the utility-space Gram denominator.
This module bounds that integer's binary length polynomially in the agent
count and the binary lengths of the item count and value bound. Rational
encoding of the complete radius is a separate theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The value-entry bound used in the utility-space Gram matrix has a
short binary representation. -/
theorem natSize_fixedAgent_entryBound_le (m V : ℕ) :
    Nat.size (2 * (m * V) + 1) ≤
      3 + Nat.size m + Nat.size V := by
  calc
    Nat.size (2 * (m * V) + 1) ≤
        Nat.size (2 * (m * V)) + 1 := natSize_succ_le _
    _ ≤ Nat.size 2 + Nat.size (m * V) + 1 := by
      have h := natSize_mul_le 2 (m * V)
      omega
    _ ≤ 2 + (Nat.size m + Nat.size V) + 1 := by
      have h := natSize_mul_le m V
      simpa only [show Nat.size 2 = 2 by decide] using
        (Nat.add_le_add_right (Nat.add_le_add_left h 2) 1)
    _ = 3 + Nat.size m + Nat.size V := by omega

/-- The explicit fixed-agent Gram denominator has polynomial binary length. -/
theorem natSize_fixedAgentGramD_le (n m V : ℕ) :
    Nat.size (fixedAgentGramD n m V) ≤
      2 + (n + 1) *
        ((n + 1) +
          (2 + Nat.size (n + 1) +
            2 * (3 + Nat.size m + Nat.size V))) := by
  have hbase := natSize_fixedAgent_entryBound_le m V
  have hgram := natSize_gramDenominator_le
    (n + 1) (n + 1) (2 * (m * V) + 1)
  dsimp [fixedAgentGramD]
  calc
    Nat.size ((n + 1).factorial *
      ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1) ^ (n + 1)) ≤
        2 + (n + 1) *
          ((n + 1) +
            (2 + Nat.size (n + 1) +
              2 * Nat.size (2 * (m * V) + 1))) := hgram
    _ ≤ 2 + (n + 1) *
          ((n + 1) +
            (2 + Nat.size (n + 1) +
              2 * (3 + Nat.size m + Nat.size V))) := by
      have hinner :
          (n + 1) + (2 + Nat.size (n + 1) +
            2 * Nat.size (2 * (m * V) + 1)) ≤
          (n + 1) + (2 + Nat.size (n + 1) +
            2 * (3 + Nat.size m + Nat.size V)) := by
        have htwo := Nat.mul_le_mul_left 2 hbase
        omega
      exact Nat.add_le_add_left (Nat.mul_le_mul_left (n + 1) hinner) 2

end FairDivision.FE
