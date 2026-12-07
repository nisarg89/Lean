import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaHeight
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.RationalOwnerScoreIntegerMatrixBits

/-!
# Radius encoding length from the original rational FE input

The common denominator and the Gram integer can be large as numbers, but
their binary lengths are polynomial in the input length. This file composes
the existing integer-size lemmas with the explicit rational-height theorem.
It does not cost an algorithm to calculate these parameters.

-/

set_option autoImplicit false

namespace FairDivision.FE

private theorem fixedAgentNatSize_max_le_sum (a b : ℕ) :
    Nat.size (max a b) ≤ Nat.size a + Nat.size b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

/-- A common numerical height cap for all entries in the rational
perturbation radius. -/
def fixedAgentEtaCommonBound (n m V : ℕ) : ℕ :=
  max 4 (max n (max m (max V (fixedAgentGramD n m V))))

theorem fixedAgentEtaCommonBound_ge_four (n m V : ℕ) :
    4 ≤ fixedAgentEtaCommonBound n m V :=
  le_max_left _ _

theorem fixedAgentEtaCommonBound_ge_n (n m V : ℕ) :
    n ≤ fixedAgentEtaCommonBound n m V := by
  exact (le_max_left n _).trans (le_max_right 4 _)

theorem fixedAgentEtaCommonBound_ge_m (n m V : ℕ) :
    m ≤ fixedAgentEtaCommonBound n m V := by
  exact (le_max_left m _).trans
    ((le_max_right n _).trans (le_max_right 4 _))

theorem fixedAgentEtaCommonBound_ge_V (n m V : ℕ) :
    V ≤ fixedAgentEtaCommonBound n m V := by
  exact (le_max_left V _).trans
    ((le_max_right m _).trans
      ((le_max_right n _).trans (le_max_right 4 _)))

theorem fixedAgentEtaCommonBound_ge_D (n m V : ℕ) :
    fixedAgentGramD n m V ≤ fixedAgentEtaCommonBound n m V := by
  exact (le_max_right V _).trans
    ((le_max_right m _).trans
      ((le_max_right n _).trans (le_max_right 4 _)))

theorem fixedAgentEtaCommonBound_size_le (n m V : ℕ) :
    Nat.size (fixedAgentEtaCommonBound n m V) ≤
      3 + Nat.size n + Nat.size m + Nat.size V +
        Nat.size (fixedAgentGramD n m V) := by
  have h1 := fixedAgentNatSize_max_le_sum V (fixedAgentGramD n m V)
  have h2 := fixedAgentNatSize_max_le_sum m
    (max V (fixedAgentGramD n m V))
  have h3 := fixedAgentNatSize_max_le_sum n
    (max m (max V (fixedAgentGramD n m V)))
  have h4 := fixedAgentNatSize_max_le_sum 4
    (max n (max m (max V (fixedAgentGramD n m V))))
  change Nat.size (max 4 (max n (max m
    (max V (fixedAgentGramD n m V))))) ≤ _
  have hFour : Nat.size 4 = 3 := by decide
  omega

/-- The binary length of the chosen radius is linear in the binary
lengths of the natural parameters and Gram denominator. -/
theorem fixedAgentEtaQ_parameterBits_le (n m V : ℕ) :
    Lax759944.BinaryWordEncoding.bitSize
      (Lax109476.RationalEncoding.encodeRational
        (fixedAgentEtaQ n m V)) ≤
      42 + 14 * (3 + Nat.size n + Nat.size m + Nat.size V +
        Nat.size (fixedAgentGramD n m V)) := by
  let U := fixedAgentEtaCommonBound n m V
  have h := fixedAgentEtaQ_encoding_bits_le_commonSize n m V U
    (fixedAgentEtaCommonBound_ge_four n m V)
    (fixedAgentEtaCommonBound_ge_n n m V)
    (fixedAgentEtaCommonBound_ge_m n m V)
    (fixedAgentEtaCommonBound_ge_V n m V)
    (fixedAgentEtaCommonBound_ge_D n m V)
  have hsize : Nat.size U ≤
      3 + Nat.size n + Nat.size m + Nat.size V +
        Nat.size (fixedAgentGramD n m V) :=
    fixedAgentEtaCommonBound_size_le n m V
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 14 hsize) 42)

/-- A polynomial expression for the radius's binary length in terms of
the original entrywise rational input-size measure. -/
def fixedAgentEtaInputBitCap (n m L : ℕ) : ℕ :=
  42 + 14 *
    (3 + Nat.size n + Nat.size m + (1 + 2 * L) +
      (2 + (n + 1) *
        ((n + 1) +
          (2 + Nat.size (n + 1) +
            2 * (3 + Nat.size m + (1 + 2 * L))))))

/-- The actual encoded `eta` supplied to the selected-minor machine has
polynomial length in the original rational table's entrywise size. -/
theorem fixedAgentEtaQ_originalInputBits_le
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    Lax759944.BinaryWordEncoding.bitSize
      (Lax109476.RationalEncoding.encodeRational
        (fixedAgentEtaQ n m (rationalTableValueBound v))) ≤
      fixedAgentEtaInputBitCap n m (rationalTableInputBits v) := by
  let V := rationalTableValueBound v
  let L := rationalTableInputBits v
  have hbase := fixedAgentEtaQ_parameterBits_le n m V
  have hV : Nat.size V ≤ 1 + 2 * L :=
    natSize_rationalTableValueBound_le_inputBits v
  have hD := natSize_fixedAgentGramD_le n m V
  have hinner :
      (n + 1) + (2 + Nat.size (n + 1) +
        2 * (3 + Nat.size m + Nat.size V)) ≤
      (n + 1) + (2 + Nat.size (n + 1) +
        2 * (3 + Nat.size m + (1 + 2 * L))) := by
    omega
  have hDbound :
      Nat.size (fixedAgentGramD n m V) ≤
        2 + (n + 1) *
          ((n + 1) + (2 + Nat.size (n + 1) +
            2 * (3 + Nat.size m + (1 + 2 * L)))) := by
    exact hD.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left (n + 1) hinner) 2)
  dsimp [fixedAgentEtaInputBitCap, V, L] at *
  omega

end FairDivision.FE
