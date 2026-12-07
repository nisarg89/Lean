import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPFreshQueryRAM
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoReplyHeight
import ArithmeticPrograms.LinearProgramming.LaxCertificateBitWordBounds
import Lax109476Proofs.RationalSizeBounds
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Resources for a literal common-gain query

All dimensions, coordinate heights, intermediate arithmetic and counted
instructions are bounded using the binary length of the two input matrices.
The source dimension is variable. In particular these bounds do not hide a
fixed market size in a constant of the polynomial.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CommonLPFreshQueryResources

open CommonLPFreshQueryRAM RationalMarketInputRAM
open Lax759944.BinaryWordEncoding
open Lax109476.RationalEncoding
open Lax109476Proofs.WordDecoding Lax109476Proofs.EncodingSize
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds
open Polynomial

/-- The copied market always has at least one buyer. No allocation or
optimality promise is needed for the query producer. -/
def Domain := {a : RationalMarketInputRAM.Input // 0 < a.agents}

def readHeight (L : ℕ) : ℕ := 2 ^ (L + 3)

noncomputable def entryPolynomial : Polynomial ℕ :=
  (3 * X) * (X * X + 2) + 3 * X + (X * X + 2)

noncomputable def capWidthPolynomial : Polynomial ℕ :=
  (X + 1) * (2 * (X + 4) + 3) + 1

/-- Numerical index budgets can themselves serve as bit-width budgets;
this generous choice remains polynomial in the literal input length. -/
noncomputable def exponentPolynomial : Polynomial ℕ :=
  (entryPolynomial + X * X + X + 12) ^ 2 + entryPolynomial +
    4 * capWidthPolynomial + 4 * X + 50

noncomputable def base (a : Domain) : ℕ :=
  2 ^ (exponentPolynomial.eval (bitSize (words a.1)))

/-- A polynomial in one length variable for every physical instruction. -/
noncomputable def instructionPolynomial : Polynomial ℕ :=
  let D := entryPolynomial
  let S := capWidthPolynomial
  (14 + ((36 * (X + 4) + 115) * (X * X) + 24) +
    ((36 * (X + 4) + 115) * (X * X) + 24)) +
  (32 + (2 + (33 * (X * X + X) + 18) + 2 +
    (38 * (X * X) + 6) +
    (((6 + (77 * X + 24) + ((144 * S + 216 + 4) * X + 12) + 6) +
      21 + 4) * X + 6)) + 2 + (33 * D + 18) +
    ((419 + 4) * D + 6 + (35 * D + 12)))

/-- The actual tape bounds its variable dimensions, not just the
numerators and denominators stored in those dimensions. -/
theorem parameters (a : RationalMarketInputRAM.Input) :
    a.agents ≤ bitSize (words a) ∧
    a.agents * a.agents ≤ bitSize (words a) ∧
    (words a).length ≤ bitSize (words a) := by
  let L := bitSize (words a)
  have hLength := Lax759944Proofs.Encoding.length_le_bitSize (words a)
  have hCount : (words a).length = 1 + 6 * (a.agents * a.agents) := by
    simp [words, encodeRows_length]
    ring
  have hSquare : a.agents * a.agents ≤ L := by
    rw [hCount] at hLength
    omega
  refine ⟨?_, hSquare, hLength⟩
  by_cases hA : a.agents = 0
  · simp [hA]
  · have hOne : 1 ≤ a.agents := by omega
    exact (Nat.le_mul_of_pos_right a.agents hOne).trans hSquare

/-- Canonical row words contain each reduced numerator and denominator
literally. Reuse the shared vector-height theorem after the imported
row-major serialization identity. -/
theorem matrix_height {A M : ℕ} (v : Fin A → Fin A → ℚ)
    (hWords : ∀ u ∈ encodeRows v, u ≤ M) :
    ∀ i g, Height (v i g) M := by
  have hFlat := FairDivision.FE.rationalPareto_encodeVector_height
    (fun t : Fin (A * A) => v t.divNat t.modNat) M
    (by simpa only [← Lax109476Proofs.RamReadMatrix.encodeRows_flat] using hWords)
  intro i g
  let index : Fin A × Fin A ≃ Fin (A * A) := finProdFinEquiv
  have h := hFlat (index (i, g))
  change Height (v (index.symm (index (i, g))).1 (index.symm (index (i, g))).2) M at h
  simpa only [index.symm_apply_apply] using h

/-- Input-derived height bounds for both matrices and all loader words. -/
theorem source_caps (a : RationalMarketInputRAM.Input) :
    let M := readHeight (bitSize (words a))
    1 ≤ M ∧ (∀ u ∈ words a, u ≤ M) ∧
    (∀ i g, Height (a.values i g) M) ∧
    (∀ i g, Height (a.allocation i g) M) := by
  dsimp
  let L := bitSize (words a)
  have hWords : ∀ u ∈ words a, u ≤ readHeight L := by
    intro u hu
    exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨Nat.one_le_pow (L + 3) 2 (by decide), hWords, ?_, ?_⟩
  · apply matrix_height
    intro u hu
    exact hWords u (by simp [words, hu])
  · apply matrix_height
    intro u hu
    exact hWords u (by simp [words, hu])

theorem entries_le (a : RationalMarketInputRAM.Input) :
    RationalCommonLP.entryCount a.agents ≤ entryPolynomial.eval (bitSize (words a)) := by
  have hA := (parameters a).1
  simp only [entryPolynomial, eval_add, eval_mul, eval_X, eval_ofNat,
    RationalCommonLP.entryCount, RationalCommonLP.row_card, RationalCommonLP.var_card]
  gcongr

/-- The imported dot-product accumulator needs only quadratically many
bits in the literal source input. -/
theorem accumulator_width (a : RationalMarketInputRAM.Input) :
    Nat.size (cap a.agents (readHeight (bitSize (words a)))) ≤
      capWidthPolynomial.eval (bitSize (words a)) := by
  have hA := (parameters a).1
  have h := cap_size a.agents (readHeight (bitSize (words a)))
  have hSize : Nat.size (readHeight (bitSize (words a))) =
      bitSize (words a) + 4 := by simp [readHeight, Nat.size_pow]
  rw [hSize] at h
  apply h.trans
  simp only [capWidthPolynomial, eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
  gcongr

/-- The common query's coordinate cap fits below the same imported
row-dot accumulator, plus one for its literal constants. -/
theorem queryHeight_le_cap_add_one (A H : ℕ) (hH : 1 ≤ H) :
    RationalCommonLP.queryHeight A H ≤ cap A H + 1 := by
  have hBase : 1 ≤ 2 * (H * H) := by nlinarith
  have hPower : (2 * (H * H)) ^ A ≤ cap A H := by
    exact Nat.pow_le_pow_right hBase (by omega)
  exact Nat.add_le_add_right
    (max_le (cap_ge A H hH).2 hPower) 1

/-- All bounds required by the fresh physical request theorem follow
from one polynomial binary exponent. -/
theorem numeric (a : Domain) :
    let H := readHeight (bitSize (words a.1))
    let B := base a
    RationalCommonLP.CommonClassifierWidth a.1.agents B ∧
    2 < B ∧ H < B ∧ 1 ≤ H ∧
    (words a.1).length < B ∧
    (∀ u ∈ words a.1, u ≤ H) ∧
    (∀ i g, Height (a.1.values i g) H) ∧
    (∀ i g, Height (a.1.allocation i g) H) ∧
    2 * (cap a.1.agents H) ^ 2 + 3 < B ∧
    RationalCommonLP.queryHeight a.1.agents H < B ∧
    RationalCommonLP.entryCount a.1.agents < B := by
  dsimp
  let L := bitSize (words a.1)
  let D := entryPolynomial.eval L
  let S := capWidthPolynomial.eval L
  let P := exponentPolynomial.eval L
  have hP : P = (D + L * L + L + 12) ^ 2 + D + 4 * S + 4 * L + 50 := by
    simp [P, exponentPolynomial, D, S]
  have hA : a.1.agents ≤ L := (parameters a.1).1
  have hLength : (words a.1).length ≤ L := (parameters a.1).2.2
  have hEntries : RationalCommonLP.entryCount a.1.agents ≤ D := entries_le a.1
  have hCap : Nat.size (cap a.1.agents (readHeight L)) ≤ S := accumulator_width a.1
  rcases source_caps a.1 with ⟨hH, hWords, hw, hx⟩
  have hSmall (k : ℕ) (hk : Nat.size k ≤ P) : k < base a :=
    (Nat.lt_size_self k).trans_le (Nat.pow_le_pow_right (by decide) hk)
  have hIndex :
      (RationalCommonLP.entryCount a.1.agents +
        a.1.agents * a.1.agents + a.1.agents + 12) ^ 2 ≤
      (D + L * L + L + 12) ^ 2 := by
    apply Nat.pow_le_pow_left
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hEntries (Nat.mul_le_mul hA hA)) hA) 12
  have hHeightSize : Nat.size
      (RationalCommonLP.queryHeight a.1.agents (readHeight L)) ≤ S + 1 := by
    exact (Nat.size_le_size (queryHeight_le_cap_add_one _ _ hH)).trans
      ((size_add_one_le _).trans (Nat.add_le_add_right hCap 1))
  have hTwo : Nat.size 2 = 2 := by decide
  have hThree : Nat.size 3 = 2 := by decide
  have hSquareSize := size_pow_le (cap a.1.agents (readHeight L)) 2
  have hMulSize := size_mul_le 2 ((cap a.1.agents (readHeight L)) ^ 2)
  have hAddSize := size_add_le (2 * (cap a.1.agents (readHeight L)) ^ 2) 3
  rw [hTwo] at hMulSize
  rw [hThree] at hAddSize
  have hBudgetSize : Nat.size (2 * (cap a.1.agents (readHeight L)) ^ 2 + 3) ≤ P := by omega
  have hReadSize : Nat.size (readHeight L) = L + 4 := by simp [readHeight, Nat.size_pow]
  refine ⟨⟨a.2, hSmall _ ((size_le_self _).trans (hIndex.trans (by omega)))⟩,
    hSmall 2 (by omega), hSmall (readHeight L) (by omega),
    hH, hSmall (words a.1).length ((size_le_self _).trans (by omega)),
    hWords, hw, hx, hSmall _ hBudgetSize,
    hSmall (RationalCommonLP.queryHeight a.1.agents (readHeight L)) (by omega),
    hSmall (RationalCommonLP.entryCount a.1.agents) ((size_le_self _).trans (by omega))⟩

/-- The counted number of instructions has a fixed polynomial bound,
including the input parser and exact rational row arithmetic. -/
theorem cost_le (a : Domain) :
    CommonLPFreshQueryRAM.programCost a.1.agents
      (readHeight (bitSize (words a.1))) (readHeight (bitSize (words a.1))) ≤
      instructionPolynomial.eval (bitSize (words a.1)) := by
  have hA := (parameters a.1).1
  have hEntries := entries_le a.1
  have hCap := accumulator_width a.1
  have hSize : Nat.size (readHeight (bitSize (words a.1))) =
      bitSize (words a.1) + 4 := by simp [readHeight, Nat.size_pow]
  simp only [CommonLPFreshQueryRAM.programCost, RationalMarketInputRAM.programCost,
    RationalCommonLP.commonLPQueryFromMatricesCost,
    RationalCommonLP.commonSourceBankCost, RationalCommonLP.buyerUtilityCost,
    instructionPolynomial, eval_add, eval_mul, eval_pow, eval_C,
    eval_X, eval_one, eval_ofNat]
  rw [hSize]
  gcongr

end CommonLPFreshQueryResources
end FairDivision.FE.Hardness
