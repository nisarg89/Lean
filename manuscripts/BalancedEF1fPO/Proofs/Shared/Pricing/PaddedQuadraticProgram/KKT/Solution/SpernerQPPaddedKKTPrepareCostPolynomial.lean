import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrepareValueBoundPolynomial
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Polynomial step bound for the uniform FE LP preprocessor

The total physical reader charges a payload scan only after its guard
bounds both dimensions by the physical tape length. Every successful
query has quartically many padded LP entries, and its per-entry rational
arithmetic uses linearly many steps in the input bit length.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTPrepareCostPolynomial

open FairDivision.FE
open FairDivision.FE.SpernerQPPaddedKKTPrepareCommandRAM
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.RationalSizeBounds

private def t (xs : List ℕ) := bitSize xs + 4
private def H (xs : List ℕ) := 2 ^ bitSize xs
private def M (xs : List ℕ) :=
  SpernerQPConcreteMaskOperandHeight.operandCap (H xs) (H xs)

private theorem t_pos (xs : List ℕ) : 1 ≤ t xs := by
  simp [t]

private theorem size_caps (xs : List ℕ) :
    Nat.size (4 * (H xs) ^ 5) ≤ 10 * t xs ∧
      Nat.size (M xs) ≤ 20 * t xs := by
  let L := bitSize xs
  let h := H xs
  let T := t xs
  have hh : 1 ≤ h := by
    dsimp [h, H]
    exact Nat.one_le_pow L 2 (by omega)
  have hsize : Nat.size h = L + 1 := by
    simp [h, H, L, Nat.size_pow]
  have hfirst := size_mul_le 4 (h ^ 5)
  have hfirstPow := size_pow_le h 5
  have h6 : h ≤ h ^ 6 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right hh (by decide : 1 ≤ 6))
  have hsum : h + 4 * h ^ 6 ≤ 5 * h ^ 6 := by omega
  have hM : M xs ≤ 50 * h ^ 12 := by
    calc
      M xs = 2 * (h + 4 * h ^ 6) ^ 2 := rfl
      _ ≤ 2 * (5 * h ^ 6) ^ 2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hsum 2)
      _ = 50 * h ^ 12 := by ring
  have hMsize := Nat.size_le_size hM
  have hMmul := size_mul_le 50 (h ^ 12)
  have hMpow := size_pow_le h 12
  constructor
  · dsimp [T, t]
    have h4 : Nat.size (4 * h ^ 5) ≤ 3 + (5 * Nat.size h + 1) := by
      have h4size : Nat.size 4 = 3 := by decide
      omega
    simpa only [h, H] using
      (show Nat.size (4 * h ^ 5) ≤ 10 * (L + 4) by omega)
  · have h50size : Nat.size 50 = 6 := by decide
    dsimp [T, t]
    simpa only [h, H] using
      (show Nat.size (M xs) ≤ 20 * (L + 4) by omega)

private theorem selector_cost_caps (xs : List ℕ) :
    SpernerQPConcreteMaskBitTotalRAM.maskCostTotal (H xs) (M xs) + 11
      ≤ 10000 * t xs ∧
    SpernerQPPaddedKKTRepeatableDatumRAM.repeatableCost (H xs) + 91
      ≤ 10000 * t xs := by
  obtain ⟨hsize4, hsizeM⟩ := size_caps xs
  have ht := t_pos xs
  constructor
  · dsimp [SpernerQPConcreteMaskBitTotalRAM.maskCostTotal]
    omega
  · dsimp [SpernerQPPaddedKKTRepeatableDatumRAM.repeatableCost,
      SpernerQPPaddedKKTConcreteDatumRAM.selectorCost]
    omega

private theorem dimension_count_caps (n m T : ℕ)
    (hT : 1 ≤ T) (hn : n ≤ T) (hm : m ≤ T) :
    spernerQPRowCount n m ≤ 8 * T ^ 2 ∧
      spernerQPPaddedKKTRowCount n m *
          spernerQPPaddedKKTSplitCount n m +
        spernerQPPaddedKKTRowCount n m +
          spernerQPPaddedKKTSplitCount n m ≤ 1024 * T ^ 4 := by
  have hnm : n * m ≤ T ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hn hm
  have hT2 : T ≤ T ^ 2 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right hT (by decide : 1 ≤ 2))
  have hN : spernerQPRowCount n m ≤ 8 * T ^ 2 := by
    dsimp [spernerQPRowCount]
    nlinarith [hnm, hn, hm, hT2]
  have hR : spernerQPPaddedKKTRowCount n m ≤ 38 * T ^ 2 := by
    rw [SpernerQPPaddedKKTParserCountsRAM.paddedRows_formula]
    nlinarith [hnm, hn, hm, hT2]
  have hS : spernerQPPaddedKKTSplitCount n m ≤ 22 * T ^ 2 := by
    rw [SpernerQPPaddedKKTParserCountsRAM.paddedSplit_formula]
    nlinarith [hnm, hn, hm, hT2]
  have hRS := Nat.mul_le_mul hR hS
  have hT2_4 : T ^ 2 ≤ T ^ 4 :=
    Nat.pow_le_pow_right hT (by decide)
  constructor
  · exact hN
  · have he : (38 * T ^ 2) * (22 * T ^ 2) =
        836 * T ^ 4 := by ring
    rw [he] at hRS
    omega

private theorem prepare_cost_bound (xs : List ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (hn : q.n ≤ t xs) (hm : q.m ≤ t xs) :
    prepareCost xs q ≤ 20000000 * (t xs) ^ 6 := by
  let T := t xs
  obtain ⟨hMaskCost, hDatumCost⟩ := selector_cost_caps xs
  obtain ⟨hN, hF⟩ := dimension_count_caps q.n q.m T
    (t_pos xs) hn hm
  have hMaskTerm := Nat.mul_le_mul hMaskCost hN
  have hDatumTerm := Nat.mul_le_mul hDatumCost hF
  have hT3_6 : T ^ 3 ≤ T ^ 6 :=
    Nat.pow_le_pow_right (t_pos xs) (by decide)
  have hT5_6 : T ^ 5 ≤ T ^ 6 :=
    Nat.pow_le_pow_right (t_pos xs) (by decide)
  have hOne : 1 ≤ T ^ 6 := Nat.one_le_pow 6 T (by omega)
  have heMask : (10000 * T) * (8 * T ^ 2) =
      80000 * T ^ 3 := by ring
  have heDatum : (10000 * T) * (1024 * T ^ 4) =
      10240000 * T ^ 5 := by ring
  rw [heMask] at hMaskTerm
  rw [heDatum] at hDatumTerm
  change (SpernerQPConcreteMaskBitTotalRAM.maskCostTotal (H xs) (M xs)+11) * spernerQPRowCount q.n q.m +
    (SpernerQPPaddedKKTRepeatableDatumRAM.repeatableCost (H xs)+91) *
      (spernerQPPaddedKKTRowCount q.n q.m * spernerQPPaddedKKTSplitCount q.n q.m + spernerQPPaddedKKTRowCount q.n q.m + spernerQPPaddedKKTSplitCount q.n q.m)+144 ≤ 20000000*T^6
  omega

private theorem payload_cost_bound (xs : List ℕ)
    (n m : ℕ) (hn : n ≤ t xs) (hm : m ≤ t xs) :
    SpernerQPPaddedKKTRawQueryPrefixConditionalRAM.payloadCost
      (H xs) n m ≤ 100000 * (t xs) ^ 3 := by
  let T := t xs
  let A := 36 * (H xs).size + 115
  have hsize : (H xs).size = bitSize xs + 1 := by
    simp [H, Nat.size_pow]
  have hA : A ≤ 100 * T := by
    dsimp [A, T, t]
    omega
  have hnm : n * m ≤ T ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hn hm
  have hT2_3 : T ^ 2 ≤ T ^ 3 :=
    Nat.pow_le_pow_right (t_pos xs) (by decide)
  have hT_3 : T ≤ T ^ 3 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (t_pos xs) (by decide : 1 ≤ 3))
  have hOne : 1 ≤ T ^ 3 := Nat.one_le_pow 3 T (by omega)
  have hmn : m + n ≤ 2 * T := by omega
  have hANM := Nat.mul_le_mul hA hnm
  have hAN := Nat.mul_le_mul hA hn
  have hAMN := Nat.mul_le_mul hA hmn
  change A*(n*m)+26+3*(A+28)+2*(A*n+26)+(A*m+26)+(A*n+26) ≤ 100000*T^3
  change A*n ≤ 100*T*T at hAN
  nlinarith [hANM, hAN, hAMN, hT2_3, hT_3, hOne]

private theorem valid_reader_cost_bound (xs : List ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (hn : q.n ≤ t xs) (hm : q.m ≤ t xs) :
    validReaderCost xs q ≤ 100000 * (t xs) ^ 3 := by
  let T := t xs
  let A := 36 * (H xs).size + 115
  have hsize : (H xs).size = bitSize xs + 1 := by
    simp [H, Nat.size_pow]
  have hA : A ≤ 100 * T := by
    dsimp [A, T, t]
    omega
  have hnm : q.n * q.m ≤ T ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hn hm
  have hT2_3 : T ^ 2 ≤ T ^ 3 :=
    Nat.pow_le_pow_right (t_pos xs) (by decide)
  have hT_3 : T ≤ T ^ 3 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (t_pos xs) (by decide : 1 ≤ 3))
  have hOne : 1 ≤ T ^ 3 := Nat.one_le_pow 3 T (by omega)
  have hmn : q.m + q.n ≤ 2 * T := by omega
  have hANM := Nat.mul_le_mul hA hnm
  have hAN := Nat.mul_le_mul hA hn
  have hAMN := Nat.mul_le_mul hA hmn
  change 139+((A*(q.n*q.m)+26)+(3*(A+28)+(2*(A*q.n+26)+(A*(q.m+q.n)+52))))+10+6 ≤ 100000*T^3
  change A*q.n ≤ 100*T*T at hAN
  nlinarith [hANM, hAN, hAMN, hT2_3, hT_3, hOne]

theorem totalCost_le_polynomial (xs : List ℕ) :
    totalCost xs ≤ 50000000 * (t xs) ^ 6 := by
  let T := t xs
  change _ ≤ 50000000*T^6
  have hlen : xs.length ≤ bitSize xs :=
    Lax109476Proofs.WordSolverSize.length_le_bitSize xs
  have hT3_6 : T ^ 3 ≤ T ^ 6 :=
    Nat.pow_le_pow_right (t_pos xs) (by decide)
  have hOne : 1 ≤ T ^ 6 := Nat.one_le_pow 6 T (t_pos xs)
  have hReader : conditionalReaderCost xs ≤ 100000 * T ^ 3 + 155 := by
    by_cases ha : SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted xs
    · have hdrop : (xs.drop 4).length ≤ xs.length := by
        simp only [List.length_drop]
        omega
      have hn : xs.headD 0 ≤ T := by
        have hh := ha.2.1
        change xs.headD 0 ≤ (xs.drop 4).length at hh
        dsimp [T, t]
        omega
      have hm : xs.tail.headD 0 ≤ T := by
        have hh := ha.2.2.1
        change xs.tail.headD 0 ≤ (xs.drop 4).length at hh
        dsimp [T, t]
        omega
      have hp := payload_cost_bound xs _ _ hn hm
      change _ ≤ 100000*T^3 at hp
      simp only [conditionalReaderCost, if_pos ha]
      change 139 + SpernerQPPaddedKKTRawQueryPrefixConditionalRAM.payloadCost (H xs) (xs.headD 0) (xs.tail.headD 0) + 16 ≤ _
      exact
        (show 139 + SpernerQPPaddedKKTRawQueryPrefixConditionalRAM.payloadCost
          (H xs) (xs.headD 0) (xs.tail.headD 0) + 16 ≤
          100000 * T ^ 3 + 155 by omega)
    · simp [conditionalReaderCost, ha]
  cases hdecode : decodeSpernerQPPaddedKKTQuery xs with
  | none =>
      simp only [totalCost, hdecode]
      omega
  | some q =>
      have hcan := spernerQPPaddedKKTQuery_decode_bitSize_le xs q hdecode
      have hdim := q.dimensions_le_bitSize
      have hn : q.n ≤ T := by dsimp [T, t]; omega
      have hm : q.m ≤ T := by dsimp [T, t]; omega
      have hValid := valid_reader_cost_bound xs q hn hm
      change _ ≤ 100000*T^3 at hValid
      have hPrep := prepare_cost_bound xs q hn hm
      change _ ≤ 20000000*T^6 at hPrep
      simp only [totalCost, hdecode]
      change conditionalReaderCost xs+(validReaderCost xs q+178+prepareCost xs q+5)≤50000000*T^6
      omega

noncomputable def costPolynomial : Polynomial ℕ :=
  Polynomial.C 50000000 * (Polynomial.X + Polynomial.C 4) ^ 6

theorem costPolynomial_eval (L : ℕ) :
    costPolynomial.eval L = 50000000 * (L + 4) ^ 6 := by
  simp [costPolynomial]

theorem totalCost_le_costPolynomial (xs : List ℕ) :
    totalCost xs ≤ costPolynomial.eval (bitSize xs) := by
  rw [costPolynomial_eval]
  exact totalCost_le_polynomial xs

end FairDivision.FE.SpernerQPPaddedKKTPrepareCostPolynomial
