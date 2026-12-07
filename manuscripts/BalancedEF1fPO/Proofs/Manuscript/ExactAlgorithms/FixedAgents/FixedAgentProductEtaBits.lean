import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductValueBits
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaDenominatorBits
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaInputBits
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentParameterBits
import Mathlib.Tactic

/-!
# Polynomial bit envelope for the product-scaled explicit radius

The counted product-scale and maximum scans obtain the value parameter
from the original rational input. The explicit eta denominator then
has a polynomial binary-size cap in the original table size and the
dimensions. This is a numeric bound; the final IMP+ expression word-fit
and TM2 transport are kept separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A concrete polynomial-size cap for the produced eta denominator. -/
def fixedAgentProductEtaDenominatorBitCap
    (n m L : ℕ) : ℕ :=
  let valueBits := 2 + 2 * L
  let gramBits := 2 + (n + 1) *
    ((n + 1) +
      (2 + Nat.size (n + 1) +
        2 * (3 + Nat.size m + valueBits)))
  18 + 7 *
    (3 + Nat.size n + Nat.size m + valueBits + gramBits)

/-- The actual natural denominator written by the eta machine has
polynomial binary length in the original rational FE table input. -/
theorem fixedAgentProductEtaDenominator_bits_le_inputBits
    {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) :
    let w := fixedAgentProductScaledValues v
    Nat.size
      (fixedAgentEtaDenominator n m
        (rationalTableValueBound w)) ≤
      fixedAgentProductEtaDenominatorBitCap
        n m (rationalTableInputBits v) := by
  dsimp
  let V := rationalTableValueBound
    (fixedAgentProductScaledValues v)
  let L := rationalTableInputBits v
  let valueBits := 2 + 2 * L
  let gramBits := 2 + (n + 1) *
    ((n + 1) +
      (2 + Nat.size (n + 1) +
        2 * (3 + Nat.size m + valueBits)))
  let U := fixedAgentEtaCommonBound n m V
  have hV : Nat.size V ≤ valueBits := by
    simpa [V, L, valueBits] using
      fixedAgentProductValueBound_bits_le_inputBits v
  have hGram := natSize_fixedAgentGramD_le n m V
  have hGramBound :
      Nat.size (fixedAgentGramD n m V) ≤ gramBits := by
    dsimp [gramBits, valueBits]
    have hInner :
        (n + 1) +
          (2 + Nat.size (n + 1) +
            2 * (3 + Nat.size m + Nat.size V)) ≤
        (n + 1) +
          (2 + Nat.size (n + 1) +
            2 * (3 + Nat.size m + (2 + 2 * L))) := by
      dsimp [valueBits, L] at hV
      omega
    exact hGram.trans
      (Nat.add_le_add_left
        (Nat.mul_le_mul_left (n + 1) hInner) 2)
  have hU := fixedAgentEtaCommonBound_size_le n m V
  have hD := fixedAgentEtaDenominator_size_le_commonSize
    n m V U hn
    (fixedAgentEtaCommonBound_ge_four n m V)
    (fixedAgentEtaCommonBound_ge_n n m V)
    (fixedAgentEtaCommonBound_ge_m n m V)
    (fixedAgentEtaCommonBound_ge_V n m V)
    (fixedAgentEtaCommonBound_ge_D n m V)
  dsimp [fixedAgentProductEtaDenominatorBitCap,
    V, L, valueBits, gramBits, U] at *
  omega

end FairDivision.FE
