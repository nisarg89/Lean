import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductCenterData
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaNumericFit
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductEtaBits
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaExpressionFit
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScaleFEPolynomial
import Mathlib.Tactic

/-!
# One explicit RAM word base for all FE preprocessing data

This base depends only on the original rational input. It is large
enough for the product fold, scaled integers, maximum scan, and final
eta denominator. Its binary size is polynomial by the earlier size
lemmas. Four concrete nested-expression evaluations in the eta
producer remain to be proved against this same base.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476Proofs.RationalArithmeticBounds

/-- Numeric cap for every scaled integer rational coordinate. -/
def fixedAgentScaledHeight (L : ℕ) : ℕ :=
  2 ^ (2 + 2 * L)

/-- The finite RAM base chosen from the original rational table. -/
def fixedAgentFullPreprocessorBase
    {n m : ℕ} (v : Fin n → Fin m → ℚ) : ℕ :=
  let L := rationalTableInputBits v
  let M := fixedAgentProductScaleM L
  2 * M ^ 2 + 4 * (n * m) + m + fixedAgentScaledHeight L +
    fixedAgentEtaDenominator n m
      (rationalTableValueBound
        (fixedAgentProductScaledValues v)) +
    fixedAgentEtaCircuitEnvelope n m
      (rationalTableValueBound
        (fixedAgentProductScaledValues v)) + 100

/-- The base satisfies the raw word inequalities needed by the
product-scale reader and value scan. -/
theorem fixedAgentFullPreprocessorBase_numeric
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    let L := rationalTableInputBits v
    let M := fixedAgentProductScaleM L
    let B := fixedAgentFullPreprocessorBase v
    1 < B ∧ M < B ∧ m < B ∧ n * m < B ∧
      2 * M ^ 2 + 3 < B ∧
      fixedAgentScaledHeight L < B ∧
      fixedAgentEtaDenominator n m
        (rationalTableValueBound
          (fixedAgentProductScaledValues v)) < B := by
  dsimp [fixedAgentFullPreprocessorBase]
  have hM : 1 ≤ fixedAgentProductScaleM
      (rationalTableInputBits v) := by
    dsimp only [fixedAgentProductScaleM]
    exact Nat.one_le_pow (rationalTableInputBits v + 2) 2 (by decide)
  have hMSquare : fixedAgentProductScaleM (rationalTableInputBits v) ≤
      fixedAgentProductScaleM (rationalTableInputBits v) ^ 2 :=
    Nat.le_self_pow (n := 2) (by decide) _
  omega

/-- The explicit base contains the sum of every eta-circuit
subexpression as a summand. -/
theorem fixedAgentFullPreprocessorBase_etaEnvelope
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    fixedAgentEtaCircuitEnvelope n m
      (rationalTableValueBound
        (fixedAgentProductScaledValues v)) <
      fixedAgentFullPreprocessorBase v := by
  dsimp [fixedAgentFullPreprocessorBase]
  omega


/-- Every product-scaled integer magnitude fits the explicit base. -/
theorem fixedAgentFullPreprocessor_scaled_word_fit
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (t : Fin (n * m)) :
    let p : Fin n × Fin m := finProdFinEquiv.symm t
    (fixedAgentProductIntegerValues v p.1 p.2).natAbs <
      fixedAgentFullPreprocessorBase v := by
  let L := rationalTableInputBits v
  let p : Fin n × Fin m := finProdFinEquiv.symm t
  have hs := fixedAgentProductIntegerValues_bits_le
    v p.1 p.2
  have hpow :
      (fixedAgentProductIntegerValues v p.1 p.2).natAbs <
      fixedAgentScaledHeight L := by
    have hpow' := Nat.lt_size_self
      (fixedAgentProductIntegerValues v p.1 p.2).natAbs
    exact hpow'.trans_le
      (Nat.pow_le_pow_right (by decide) (by
        change Nat.size (fixedAgentProductIntegerValues v p.1 p.2).natAbs ≤
          1 + 2 * L at hs
        omega))
  exact hpow.trans
    (fixedAgentFullPreprocessorBase_numeric v).2.2.2.2.2.1

/-- Each reduced integer coordinate in the machine output fits the
same explicit rational-height cap. -/
theorem fixedAgentFullPreprocessor_scaled_height
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    ∀ q ∈ List.ofFn (fixedAgentProductCenter v),
      Height q
        (fixedAgentScaledHeight (rationalTableInputBits v)) := by
  intro q hq
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
  let p : Fin n × Fin m := finProdFinEquiv.symm t
  have hs := fixedAgentProductIntegerValues_bits_le
    v p.1 p.2
  have hMag :
      (fixedAgentProductIntegerValues v p.1 p.2).natAbs ≤
        fixedAgentScaledHeight (rationalTableInputBits v) := by
    exact ((Nat.lt_size_self _).trans_le
      (Nat.pow_le_pow_right (by decide)
        (by omega : Nat.size
          (fixedAgentProductIntegerValues v p.1 p.2).natAbs ≤
            2 + 2 * rationalTableInputBits v))).le
  change
    (((fixedAgentProductIntegerValues v p.1 p.2 : ℤ) : ℚ).num.natAbs ≤ _) ∧
    (((fixedAgentProductIntegerValues v p.1 p.2 : ℤ) : ℚ).den ≤ _)
  simpa only [Rat.num_intCast, Rat.den_intCast] using
    (show
      (fixedAgentProductIntegerValues v p.1 p.2).natAbs ≤
        fixedAgentScaledHeight (rationalTableInputBits v) ∧
      1 ≤ fixedAgentScaledHeight (rationalTableInputBits v)
      from ⟨hMag, by
        dsimp only [fixedAgentScaledHeight]
        exact Nat.one_le_pow (2 + 2 * rationalTableInputBits v) 2 (by decide)⟩)

end FairDivision.FE
