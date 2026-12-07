import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrepareCommandRAM
import Mathlib.Tactic

/-!
# A uniform polynomial word width for FE padded-LP preparation

The largest intermediate register is the integer cross-product in the
active-row slack comparison. Its magnitude is at most a fixed multiple
of the thirtieth power of `2^(bitSize xs)`. Thus a linear word width
suffices, including zero scale and unreduced accepted rational words.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTPrepareValueBoundPolynomial

open FairDivision.FE
open Lax759944.BinaryWordEncoding

private def H (xs : List ℕ) := 2 ^ bitSize xs
private def R (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTRowCount q.n q.m
private def S (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTSplitCount q.n q.m
private def F (q : SpernerQPPaddedKKTQuery) :=
  R q * S q + R q + S q
private def M (xs : List ℕ) :=
  SpernerQPConcreteMaskOperandHeight.operandCap (H xs) (H xs)

def width (L : ℕ) : ℕ := 128 * (L + 4)

theorem header_caps (xs : List ℕ) (q : SpernerQPPaddedKKTQuery)
    (hdecode : decodeSpernerQPPaddedKKTQuery xs = some q) :
    q.n ≤ H xs ∧ q.m ≤ H xs ∧ q.D ≤ H xs ∧ q.C ≤ H xs := by
  have hcan := spernerQPPaddedKKTQuery_decode_bitSize_le xs q hdecode
  have hdim := q.dimensions_le_bitSize
  have hpow : bitSize xs < H xs := by
    dsimp [H]
    exact Nat.lt_two_pow_self
  have hDsize : q.D.size ≤ bitSize q.encode :=
    Lax109476Proofs.WordSolverSize.member_size_le
      (by simp [SpernerQPPaddedKKTQuery.encode] : q.D ∈ q.encode)
  have hCsize : q.C.size ≤ bitSize q.encode :=
    Lax109476Proofs.WordSolverSize.member_size_le
      (by simp [SpernerQPPaddedKKTQuery.encode] : q.C ∈ q.encode)
  have hD : q.D ≤ H xs :=
    (Nat.lt_size_self q.D).le.trans
      (Nat.pow_le_pow_right (by decide) (hDsize.trans hcan))
  have hC : q.C ≤ H xs :=
    (Nat.lt_size_self q.C).le.trans
      (Nat.pow_le_pow_right (by decide) (hCsize.trans hcan))
  exact ⟨by omega, by omega, hD, hC⟩

private theorem numeric_cap (xs : List ℕ) (q : SpernerQPPaddedKKTQuery)
    (hn : q.n ≤ H xs) (hm : q.m ≤ H xs)
    (hD : q.D ≤ H xs) (hC : q.C ≤ H xs) :
    SpernerQPPaddedKKTPrepareExplicitBoundDynamicRAM.valueBound xs q ≤
      65536 * (H xs) ^ 30 := by
  let h := H xs
  have hh : 1 ≤ h := by
    dsimp [h, H]
    exact Nat.one_le_pow (bitSize xs) 2 (by omega)
  have h2 : h ≤ h ^ 2 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right hh (by decide : 1 ≤ 2))
  have h30 : 1 ≤ h ^ 30 := Nat.one_le_pow 30 h (by omega)
  have h4_30 : h ^ 4 ≤ h ^ 30 :=
    Nat.pow_le_pow_right hh (by decide)
  have h2_30 : h ^ 2 ≤ h ^ 30 :=
    Nat.pow_le_pow_right hh (by decide)
  have h6_30 : h ^ 6 ≤ h ^ 30 :=
    Nat.pow_le_pow_right hh (by decide)
  have h10_30 : h ^ 10 ≤ h ^ 30 :=
    Nat.pow_le_pow_right hh (by decide)
  have h24_30 : h ^ 24 ≤ h ^ 30 :=
    Nat.pow_le_pow_right hh (by decide)
  have hnm : q.n * q.m ≤ h ^ 2 := by
    simpa [h, pow_two] using Nat.mul_le_mul hn hm
  have hR : R q ≤ 38 * h ^ 2 := by
    dsimp [R]
    rw [SpernerQPPaddedKKTParserCountsRAM.paddedRows_formula]
    nlinarith [hnm, hn, hm, h2]
  have hS : S q ≤ 22 * h ^ 2 := by
    dsimp [S]
    rw [SpernerQPPaddedKKTParserCountsRAM.paddedSplit_formula]
    nlinarith [hnm, hn, hm, h2]
  have hRS : R q * S q ≤ 836 * h ^ 4 := by
    calc
      R q * S q ≤ (38 * h ^ 2) * (22 * h ^ 2) :=
        Nat.mul_le_mul hR hS
      _ = 836 * h ^ 4 := by ring
  have hF : F q ≤ 1024 * h ^ 4 := by
    dsimp [F]
    have h2_4 : h ^ 2 ≤ h ^ 4 :=
      Nat.pow_le_pow_right hh (by decide)
    omega
  have h6 : h ≤ h ^ 6 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right hh (by decide : 1 ≤ 6))
  have hM : M xs ≤ 50 * h ^ 12 := by
    have hsum : h + 4 * h ^ 6 ≤ 5 * h ^ 6 := by omega
    calc
      M xs = 2 * (h + 4 * h ^ 6) ^ 2 := rfl
      _ ≤ 2 * (5 * h ^ 6) ^ 2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hsum 2)
      _ = 50 * h ^ 12 := by ring
  have hM2 : (M xs) ^ 2 ≤ 2500 * h ^ 24 := by
    calc
      (M xs) ^ 2 ≤ (50 * h ^ 12) ^ 2 :=
        Nat.pow_le_pow_left hM 2
      _ = 2500 * h ^ 24 := by ring
  have hScale : SpernerQPSlackThresholdCompareRAM.scale q.D q.C ≤
      h ^ 3 := by
    dsimp [SpernerQPSlackThresholdCompareRAM.scale]
    calc
      q.D ^ 2 * q.C ≤ h ^ 2 * h :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) hC
      _ = h ^ 3 := by ring
  have hScale2 :
      (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 ≤
        h ^ 6 := by
    calc
      _ ≤ (h ^ 3) ^ 2 := Nat.pow_le_pow_left hScale 2
      _ = h ^ 6 := by ring
  have hMask :
      2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
        (2 * (M xs) ^ 2 + 1) + 3 ≤ 10005 * h ^ 30 := by
    have h1 : 2 * (M xs) ^ 2 + 1 ≤ 5000 * h ^ 24 + 1 := by omega
    have hc := Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 hScale2) h1
    have hpower : h ^ 6 * h ^ 24 = h ^ 30 := by rw [← pow_add]
    have h6bound : h ^ 6 ≤ h ^ 30 := h6_30
    nlinarith [hc, hpower, h6bound, h30]
  have hCount : 100 * (h + 4) ^ 2 ≤ 2500 * h ^ 30 := by
    have hsum : h + 4 ≤ 5 * h := by omega
    have hsq := Nat.pow_le_pow_left hsum 2
    nlinarith [hsq, h2_30]
  have hRhs : 2 * (4 * h ^ 5) ^ 2 + 3 ≤
      35 * h ^ 30 := by
    have hp : h ^ 10 ≤ h ^ 30 := h10_30
    have he : (4 * h ^ 5) ^ 2 = 16 * h ^ 10 := by ring
    nlinarith [hp, h30, he]
  have hLP : 4 * h ^ 6 ≤ 4 * h ^ 30 :=
    Nat.mul_le_mul_left 4 h6_30
  have hAdd : 2 * (M xs) ^ 2 + 3 ≤ 5003 * h ^ 30 := by
    nlinarith [hM2, h24_30, h30]
  have hD30 : q.D ≤ h ^ 30 := hD.trans
    (by simpa only [pow_one] using
      (Nat.pow_le_pow_right hh (by decide : 1 ≤ 30)))
  have hC30 : q.C ≤ h ^ 30 := hC.trans
    (by simpa only [pow_one] using
      (Nat.pow_le_pow_right hh (by decide : 1 ≤ 30)))
  have hF30 : F q ≤ 1024 * h ^ 30 :=
    hF.trans (Nat.mul_le_mul_left 1024 h4_30)
  have hMterm :
      2 * (SpernerQPConcreteMaskOperandHeight.operandCap h h) ^ 2 + 3
        ≤ 5003 * h ^ 30 := by
    simpa [M, h] using hAdd
  dsimp [SpernerQPPaddedKKTPrepareExplicitBoundDynamicRAM.valueBound]
  change 10 + q.D + q.C + F q +
    100 * (h + 4) ^ 2 +
    (2 * (4 * h ^ 5) ^ 2 + 3) + 4 * h ^ 6 +
    (2 * (M xs) ^ 2 + 3) +
    (2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
      (2 * (M xs) ^ 2 + 1) + 3) ≤ 65536 * h ^ 30
  omega

theorem valueBound_lt_wordBound (xs : List ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (hdecode : decodeSpernerQPPaddedKKTQuery xs = some q) :
    SpernerQPPaddedKKTPrepareExplicitBoundDynamicRAM.valueBound xs q <
      2 ^ width (bitSize xs) := by
  obtain ⟨hn, hm, hD, hC⟩ := header_caps xs q hdecode
  have hcap := numeric_cap xs q hn hm hD hC
  have hpow : 65536 * (H xs) ^ 30 =
      2 ^ (16 + 30 * bitSize xs) := by
    rw [Nat.mul_comm 30 _, pow_add, pow_mul]
    rfl
  rw [hpow] at hcap
  exact hcap.trans_lt (Nat.pow_lt_pow_right (by decide)
    (by dsimp [width]; omega))

theorem reader_guard_lt_wordBound (xs : List ℕ) :
    100 * (H xs + 4) ^ 2 < 2 ^ width (bitSize xs) := by
  let h := H xs
  have hh : 1 ≤ h := by
    dsimp [h, H]
    exact Nat.one_le_pow (bitSize xs) 2 (by omega)
  have hsum : h + 4 ≤ 5 * h := by omega
  have hsq : 100 * (h + 4) ^ 2 ≤ 2500 * h ^ 2 := by
    calc
      100 * (h + 4) ^ 2 ≤ 100 * (5 * h) ^ 2 :=
        Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hsum 2)
      _ = 2500 * h ^ 2 := by ring
  have hpow : 2500 * h ^ 2 ≤ 2 ^ (12 + 2 * bitSize xs) := by
    have hc : 2500 ≤ 2 ^ 12 := by norm_num
    calc
      2500 * h ^ 2 ≤ 2 ^ 12 * h ^ 2 :=
        Nat.mul_le_mul_right _ hc
      _ = 2 ^ (12 + 2 * bitSize xs) := by
        rw [Nat.mul_comm 2 _, pow_add, pow_mul]
        rfl
  have he : 12 + 2 * bitSize xs < width (bitSize xs) := by
    dsimp [width]
    omega
  exact (hsq.trans hpow).trans_lt
    (Nat.pow_lt_pow_right (by decide) he)

end FairDivision.FE.SpernerQPPaddedKKTPrepareValueBoundPolynomial
