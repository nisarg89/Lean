import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentFullPreprocessorNumericWidth
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaEnvelopePolynomialBits
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductEtaBits
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductValueBits
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Polynomial binary width of the full FE preprocessor RAM base

The explicit base is a sum of the product-scale guard, coordinate
count, scaled-entry cap, actual eta denominator, and fixed arithmetic
subterm envelope. The preceding bit lemmas bound every summand by a
polynomial in the original rational input size. This is the remaining
numeric width bridge for the restricted RAM-to-Turing transfer.

-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Coarse displayed polynomial-size bit cap for the actual RAM base. -/
def fixedAgentPreprocessorBaseBitCap
    (n m L : ℕ) : ℕ :=
  3000 + 200 *
    (Nat.size n + Nat.size m + Nat.size (n * m) + L +
      fixedAgentProductEtaDenominatorBitCap n m L)

/-- The chosen RAM base has polynomial binary length in original input
parameters, uniformly over all item counts at fixed agent count. -/
theorem fixedAgentFullPreprocessorBase_bits_le
    {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) :
    Nat.size (fixedAgentFullPreprocessorBase v) ≤
      fixedAgentPreprocessorBaseBitCap
        n m (rationalTableInputBits v) := by
  let L := rationalTableInputBits v
  let N := n * m
  let M := fixedAgentProductScaleM L
  let S := fixedAgentScaledHeight L
  let V := rationalTableValueBound
    (fixedAgentProductScaledValues v)
  let D := fixedAgentEtaDenominator n m V
  let E := fixedAgentEtaCircuitEnvelope n m V
  let a := 2 * M ^ 2
  let b := a + 4 * N
  let c := b + m
  let d := c + S
  let e := d + D
  let f := e + E
  have hMsize : Nat.size M = L + 3 := by
    dsimp [M, fixedAgentProductScaleM]
    rw [Nat.size_pow]
  have hSsize : Nat.size S = 3 + 2 * L := by
    dsimp [S, fixedAgentScaledHeight]
    rw [Nat.size_pow]
    omega
  have haSize : Nat.size a ≤ 2 * L + 8 := by
    -- The source guard is an exact power of two, so retain its exact width.
    dsimp [a,M,fixedAgentProductScaleM]
    rw [← pow_mul,← pow_succ',Nat.size_pow]
    omega
  have hbMul := Lax109476Proofs.RationalSizeBounds.size_mul_le
    4 N
  have h4N : Nat.size (4 * N) ≤ 3 + Nat.size N := by
    have hFour : Nat.size 4 = 3 := by decide
    omega
  have hV : Nat.size V ≤ 2 + 2 * L := by
    simpa [V, L] using
      fixedAgentProductValueBound_bits_le_inputBits v
  have hD : Nat.size D ≤
      fixedAgentProductEtaDenominatorBitCap n m L := by
    simpa [D, V, L] using
      fixedAgentProductEtaDenominator_bits_le_inputBits hn v
  have hE : Nat.size E ≤ 2000 + 140 *
      (Nat.size n + Nat.size m + Nat.size V + Nat.size D) :=
    fixedAgentEtaCircuitEnvelope_size_le (n := n) (m := m) (V := V) hn
  have hInputCap : 2 * L ≤ fixedAgentProductEtaDenominatorBitCap n m L := by
    dsimp [fixedAgentProductEtaDenominatorBitCap]
    omega
  have hAdd1 := Lax109476Proofs.RationalSizeBounds.size_add_le
    a (4 * N)
  have hAdd2 := Lax109476Proofs.RationalSizeBounds.size_add_le
    b m
  have hAdd3 := Lax109476Proofs.RationalSizeBounds.size_add_le
    c S
  have hAdd4 := Lax109476Proofs.RationalSizeBounds.size_add_le
    d D
  have hAdd5 := Lax109476Proofs.RationalSizeBounds.size_add_le
    e E
  have hAdd6 := Lax109476Proofs.RationalSizeBounds.size_add_le
    f 100
  have hHundred : Nat.size 100 = 7 := by decide
  change Nat.size (f + 100) ≤ 3000 + 200 *
    (Nat.size n + Nat.size m + Nat.size N + L +
      fixedAgentProductEtaDenominatorBitCap n m L)
  dsimp [f, e, d, c, b] at hAdd1 hAdd2 hAdd3 hAdd4 hAdd5 hAdd6 ⊢
  omega

end FairDivision.FE
