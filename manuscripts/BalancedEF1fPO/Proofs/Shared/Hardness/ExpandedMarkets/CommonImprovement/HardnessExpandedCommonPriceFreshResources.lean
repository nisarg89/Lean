import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedCommonPriceFreshRAM
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import Lax109476Proofs.RationalSizeBounds
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Input-derived resources for minimal prices and expenditures

The largest intermediate is the imported row-dot accumulator at the
price height `2 H^3`. Its bit length is polynomial in the actual input
word length. This supplies every price, product, comparison, parser and
expenditure bound of the initialized physical stage.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CommonPriceFreshResources

open CommonPriceFreshRAM
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.EncodingSize
open Lax109476Proofs.RamDotProduct
open Lax109476Proofs.RationalSizeBounds
open Polynomial

def readHeight (L : ℕ) : ℕ := 2 ^ (L + 3)

noncomputable def priceWidthPolynomial : Polynomial ℕ := 3 * (X + 4) + 3

noncomputable def capWidthPolynomial : Polynomial ℕ :=
  (X + 1) * (2 * priceWidthPolynomial + 3) + 1

noncomputable def exponentPolynomial : Polynomial ℕ :=
  (X * X + X + 10) ^ 2 + 4 * capWidthPolynomial + 4 * X + 100

noncomputable def base (a : Input) : ℕ :=
  FairDivision.FE.PolynomialBaseProgramTM2.base exponentPolynomial (CommonPriceInputRAM.words a)

noncomputable def scoreArithmeticPolynomial : Polynomial ℕ :=
  (72 * (X + 4) + 64) + 6 + 6 + (72 * (2 * (X + 4)) + 100)

noncomputable def priceInstructionPolynomial : Polynomial ℕ :=
  (2 + (71 * (X * X) + 24) + 2 + (71 * X + 24) + (71 * X + 24) + 6) +
    2 + (33 * (X * X) + 18) +
    ((80 + scoreArithmeticPolynomial) * (X * X) + 6) +
    (2 + (33 * X + 18) + (((6 + ((91 + 4) * X + 6)) + 25 + 4) * X + 6))

noncomputable def expenditureInstructionPolynomial : Polynomial ℕ :=
  6 + (((6 + ((144 * capWidthPolynomial + 216 + 4) * X + 12) +
    6 + 6 + 72 + 4) + 4) * X + 6) + 6

noncomputable def instructionPolynomial : Polynomial ℕ :=
  ((14 + ((36 * (X + 4) + 115) * (X * X) + 24) +
    ((36 * (X + 4) + 115) * (X * X) + 24)) + 2 +
      ((36 * (X + 4) + 115) * X + 24) + ((36 * (X + 4) + 115) * X + 24)) +
  priceInstructionPolynomial + expenditureInstructionPolynomial +
  (2 + 2 + (35 * (X * X) + 6) + (35 * (X * X) + 6) + 2 + (35 * X + 6) + 6 + 10)

/-- The input contains the entire square source matrices. -/
theorem parameters (a : Input) :
    a.market.1.agents ≤ bitSize (CommonPriceInputRAM.words a) ∧
    (CommonPriceInputRAM.words a).length ≤ bitSize (CommonPriceInputRAM.words a) := by
  have h := CommonLPFreshQueryResources.parameters a.market.1
  have hPart : bitSize (RationalMarketInputRAM.words a.market.1) ≤
      bitSize (CommonPriceInputRAM.words a) := by
    simp only [CommonPriceInputRAM.words, bitSize_append]
    omega
  exact ⟨h.1.trans hPart,
    Lax759944Proofs.Encoding.length_le_bitSize (CommonPriceInputRAM.words a)⟩

theorem cap_width (a : Input) :
    let L := bitSize (CommonPriceInputRAM.words a)
    Nat.size (cap a.market.1.agents (2 * (readHeight L) ^ 3)) ≤
      capWidthPolynomial.eval L := by
  dsimp
  let L := bitSize (CommonPriceInputRAM.words a)
  let H := readHeight L
  have hH : Nat.size H = L + 4 := by simp [H, readHeight, Nat.size_pow]
  have hPow := size_pow_le H 3
  have hMul := size_mul_le 2 (H ^ 3)
  have hTwo : Nat.size 2 = 2 := by decide
  rw [hTwo] at hMul
  have hK : Nat.size (2 * H ^ 3) ≤ priceWidthPolynomial.eval L := by
    simp only [priceWidthPolynomial, eval_add, eval_mul, eval_X, eval_ofNat]
    omega
  have h := cap_size a.market.1.agents (2 * H ^ 3)
  have hA := (parameters a).1
  exact h.trans (by
    simp only [capWidthPolynomial, eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
    gcongr)

/-- The displayed base discharges every numerical premise in the
initialized common-price/expenditure source theorem. -/
theorem numeric (a : Input) :
    let L := bitSize (CommonPriceInputRAM.words a)
    let H := readHeight L
    let B := base a
    1 ≤ H ∧ H < B ∧
    (CommonPriceInputRAM.words a).length < B ∧
    (∀ u ∈ CommonPriceInputRAM.words a, u ≤ H) ∧
    MinimalPriceFromDualRAM.WordBounds a.market.1.agents H B ∧
    2 * (cap a.market.1.agents (2 * H ^ 3)) ^ 2 + 3 < B := by
  dsimp
  let L := bitSize (CommonPriceInputRAM.words a)
  let H := readHeight L
  let K := 2 * H ^ 3
  let C := cap a.market.1.agents K
  let S := capWidthPolynomial.eval L
  let P := exponentPolynomial.eval L
  have hP : P = (L * L + L + 10) ^ 2 + 4 * S + 4 * L + 100 := by
    simp [P, exponentPolynomial, S]
  have hH : 1 ≤ H := Nat.one_le_pow (L + 3) 2 (by decide)
  have hHsize : Nat.size H = L + 4 := by simp [H, readHeight, Nat.size_pow]
  have hA : a.market.1.agents ≤ L := (parameters a).1
  have hLength : (CommonPriceInputRAM.words a).length ≤ L := (parameters a).2
  have hCap := cap_width a
  have hSmall (k : ℕ) (hk : Nat.size k ≤ P) : k < base a :=
    (Nat.lt_size_self k).trans_le (Nat.pow_le_pow_right (by decide) hk)
  have hWords : ∀ u ∈ CommonPriceInputRAM.words a, u ≤ H := by
    intro u hu
    exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hPowSize := size_pow_le C 2
  have hMulSize := size_mul_le 2 (C ^ 2)
  have hAddSize := size_add_le (2 * C ^ 2) 3
  have hTwo : Nat.size 2 = 2 := by decide
  have hThree : Nat.size 3 = 2 := by decide
  rw [hTwo] at hMulSize
  rw [hThree] at hAddSize
  have hArithmetic : 2 * C ^ 2 + 3 < base a := by
    apply hSmall
    change Nat.size C ≤ S at hCap
    omega
  have hDimBound : a.market.1.agents * a.market.1.agents + a.market.1.agents + 1 ≤
      L * L + L + 10 := by
    have hSquare := Nat.mul_le_mul hA hA
    omega
  have hDim : a.market.1.agents * a.market.1.agents + a.market.1.agents + 1 < base a := by
    apply hSmall
    apply (size_le_self _).trans
    have hSquare : L * L + L + 10 ≤ (L * L + L + 10) ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_self _
    exact hDimBound.trans (hSquare.trans (by omega))
  have hH2 : H ≤ H * H := Nat.le_mul_of_pos_right H hH
  have hH3 : H * H ≤ (H * H) * H := Nat.le_mul_of_pos_right _ hH
  have hK : 1 ≤ K := by
    have hPow := Nat.one_le_pow 3 H (Nat.zero_lt_one.trans_le hH)
    dsimp [K]
    omega
  have hKC : K ≤ C := (cap_ge _ _ hK).2
  have hSquareK : H * H ≤ K := hH3.trans (by
    dsimp [K]
    rw [pow_succ, pow_two]
    omega)
  have hSquareC : H * H ≤ C := hSquareK.trans hKC
  have hCB : C < base a := by
    have hSquare : C ≤ C ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
    exact hSquare.trans_lt (by omega)
  have hWidth : MinimalPriceFromDualRAM.WordBounds a.market.1.agents H (base a) := by
    refine ⟨hDim, hSquareC.trans_lt hCB, ?_, ?_, ?_⟩
    · have hMono : 2 * H ^ 2 + 3 ≤ 2 * C ^ 2 + 3 := by
        have hHC : H ≤ C := hH2.trans hSquareC
        gcongr
      exact hMono.trans_lt hArithmetic
    · exact (by gcongr : 2 * (H * H) ^ 2 + 3 ≤ 2 * C ^ 2 + 3).trans_lt hArithmetic
    · exact (by gcongr : 2 * (2 * H ^ 3) ^ 2 + 3 ≤ 2 * C ^ 2 + 3).trans_lt hArithmetic
  exact ⟨hH, hSmall _ (by rw [hHsize]; omega),
    hSmall _ ((size_le_self _).trans (by omega)), hWords, hWidth, hArithmetic⟩

/-- The literal instruction budget is bounded by the stated polynomial. -/
theorem cost_le (a : Input) :
    programCost a.market.1.agents (readHeight (bitSize (CommonPriceInputRAM.words a))) ≤
      instructionPolynomial.eval (bitSize (CommonPriceInputRAM.words a)) := by
  have hA := (parameters a).1
  have hCap := cap_width a
  have hHsize : Nat.size (readHeight (bitSize (CommonPriceInputRAM.words a))) =
      bitSize (CommonPriceInputRAM.words a) + 4 := by simp [readHeight, Nat.size_pow]
  have hH2size := size_mul_le (readHeight (bitSize (CommonPriceInputRAM.words a)))
    (readHeight (bitSize (CommonPriceInputRAM.words a)))
  simp only [programCost, CommonPriceInputRAM.programCost, RationalMarketInputRAM.programCost,
    MinimalPriceFromDualRAM.programCost, MinimalPriceFromDualRAM.prepareScoreSourceCost,
    FairDivision.FE.ComparisonRecipientScoreEntryRAM.scoreArithmeticCost,
    MinimalPriceVectorRAM.programCost, MinimalPriceVectorRAM.priceStepCost,
    MinimalPriceScanRAM.scanOnePriceCost, MaximumSpendingRAM.programCost,
    MaximumSpendingRAM.bodyCost, emitCost, instructionPolynomial,
    priceInstructionPolynomial, scoreArithmeticPolynomial, expenditureInstructionPolynomial,
    eval_add, eval_mul, eval_X, eval_ofNat]
  rw [hHsize] at hH2size ⊢
  gcongr <;> omega

end CommonPriceFreshResources
end FairDivision.FE.Hardness
