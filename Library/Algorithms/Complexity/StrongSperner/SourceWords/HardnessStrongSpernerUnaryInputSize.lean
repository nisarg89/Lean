import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryInputCodec
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperSourceSize
import Mathlib.Tactic

/-!
# Polynomial size of the exact restricted source word in public input

The unary public dimensions charge the paper's M-dependent copy and
coordinate-decoder work. The bound here is an explicit polynomial of
the Boolean input word length. It does not yet certify a machine that
constructs the word.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryInputCodec

open StrongSpernerPaperSourceSize

/-- A paper raw gate budget is monotone in all three public size
parameters. The copy count and sorter budget use only nonnegative
products and powers. -/
theorem rawGateBudget_mono
    {N M gates X : ℕ}
    (hN : N ≤ X) (hM : M ≤ X)
    (hg : gates ≤ X) :
    rawGateBudget N M gates ≤
      rawGateBudget X X X := by
  dsimp [rawGateBudget, paperCopyCount]
  gcongr

/-- The explicit polynomial chosen for the public input runtime
accounting. No binary-length claim about M is hidden in this name. -/
def restrictedOutputBitPolynomial (L : ℕ) : ℕ :=
  500 * (rawGateBudget L L L + 1) ^ 2

/-- The computable paper feedback and fanout circuit has output length
bounded by the declared polynomial in its public unary source word. -/
theorem restrictedPaperSourceBits_length_le_inputPolynomial
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    (strongSpernerRestrictedPaperSourceBits
      C hN hM).length ≤
      restrictedOutputBitPolynomial
        (strongSpernerCircuitBits C).length := by
  let L := (strongSpernerCircuitBits C).length
  have hdim := dimensions_le_word_length C
  have hN' : N ≤ L := by omega
  have hM' : M ≤ L := by omega
  have hg' : gates ≤ L := by omega
  have hraw := rawGateBudget_mono hN' hM' hg'
  have hsum : rawGateBudget N M gates + 1 ≤
      rawGateBudget L L L + 1 := by omega
  have hpow : (rawGateBudget N M gates + 1) ^ 2 ≤
      (rawGateBudget L L L + 1) ^ 2 :=
    Nat.pow_le_pow_left hsum 2
  exact (computableRestrictedPaperSourceBits_length_le_budget
    C hN hM).trans
      (by simpa [restrictedOutputBitPolynomial, L]
        using Nat.mul_le_mul_left 500 hpow)

end StrongSpernerUnaryInputCodec
end FairDivision.FE.Hardness
