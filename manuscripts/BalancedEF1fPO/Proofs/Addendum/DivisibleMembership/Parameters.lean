import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.CloneWords
import FairDivision.Markets.Matching.WeightMap
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedDyadicParameters
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedWordLinear
import ArithmeticPrograms.Rational.RationalEntryOutputBits
import Lax109476Proofs.RationalReconstruction

/-! A common polynomial-bit bound for the signed valuations, ratio, and weight floor. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership.Parameters

open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization
open RationalWordOpsFP BoundedLaxFieldsFP

def valuationBound (length : ℕ) : ℕ := 2 ^ length
def ratio (length : ℕ) : ℚ := (1 / 4 : ℚ) ^ (2 * length + 1)
def floor (length N : ℕ) : ℚ := (1 / 4 : ℚ) ^ ((2 * length + 1) * N + 1)
def priceLimit (length N : ℕ) : ℚ := 8 * (N + 1 : ℕ) * (valuationBound length : ℚ)

def valuationBoundWord (z : Word) : Word :=
  field 0 ++ FoldedDyadicParameters.powerField z.length ++ field 1

def floorWord (z : Word) : Word :=
  RationalWordInputsFP.dyadic ((2 * z.length + 1) * CloneWords.squareSize z + 1)

noncomputable def priceLimitWord (z : Word) : Word :=
  run .mul (rat 8) (run .mul (FoldedWordLinear.natRat (CloneWords.squareSize z + 1))
    (valuationBoundWord z))

theorem fields_fp : valuationBoundWord ∈ FP ∧ floorWord ∈ FP ∧ priceLimitWord ∈ FP := by
  have hlen := UnaryFn.length id_mem_FP
  have hN : UnaryFn CloneWords.squareSize := SpernerPublicInputValidation.count_unary
  have hV : valuationBoundWord ∈ FP :=
    Cobham.appendFn_mem_FP
      (Cobham.appendFn_mem_FP (constFn_mem_FP _) (FoldedDyadicParameters.powerField_fp hlen))
      (constFn_mem_FP _)
  have hE := ((((UnaryFn.const 2).mul hlen).add (UnaryFn.const 1)).mul hN).add (UnaryFn.const 1)
  exact ⟨hV, RationalWordInputsFP.dyadic_fp hE, run_mem_FP .mul (constFn_mem_FP _)
    (run_mem_FP .mul (FoldedWordLinear.nat_fp (hN.add (UnaryFn.const 1))) hV)⟩

theorem fields_exact (z : Word) :
    valuationBoundWord z = rat (valuationBound z.length) ∧
    floorWord z = rat (floor z.length (CloneWords.squareSize z)) ∧
    priceLimitWord z = rat (priceLimit z.length (CloneWords.squareSize z)) := by
  have hV : valuationBoundWord z = rat (valuationBound z.length) := by
    rw [valuationBoundWord, FoldedDyadicParameters.powerField_exact]
    exact FoldedWordLinear.nat_word _
  exact ⟨hV, RationalWordInputsFP.dyadic_rat _, by
    simp [priceLimitWord, hV, FoldedWordLinear.nat_word, run_rat, Op.eval, priceLimit, mul_assoc]⟩

theorem floor_bounds (length N : ℕ) :
    0 < (floor length N : ℝ) ∧ (floor length N : ℝ) < (ratio length : ℝ) ^ N := by
  have h : floor length N = ratio length ^ N * (1 / 4 : ℚ) := by
    rw [floor, ratio, pow_succ, pow_mul]
  have hpos : 0 < (ratio length : ℝ) := by unfold ratio; positivity
  rw [h, Rat.cast_mul, Rat.cast_pow]
  exact ⟨by positivity, mul_lt_of_lt_one_right (pow_pos hpos _) (by norm_num)⟩

private theorem ratio_eq (L : ℕ) : ratio L = 1 / (4 * (valuationBound L : ℚ) ^ 4) := by
  have heq : (4 : ℚ) ^ (2 * L) = (valuationBound L : ℚ) ^ 4 := by
    rw [valuationBound, Nat.cast_pow, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    omega
  rw [ratio, pow_succ, one_div_pow, heq]
  field_simp

theorem clone_parameter_correct {n m : ℕ} (_hn : 0 < n) (_hm : 0 < m)
    (v : Fin n → Fin m → ℚ) :
    let length := (rationalInstanceBits v).length
    let N := n * m
    let rv : Fin N → Fin N → ℝ := fun i g => ((cloneValues v i g : ℚ) : ℝ)
    RatioSeparator rv (ratio length : ℝ) ∧
      (∀ i g, |rv i g| ≤ (valuationBound length : ℝ)) ∧
      4 * ((N + 1 : ℕ) : ℝ) * (valuationBound length : ℝ) < (priceLimit length N : ℝ) := by
  dsimp only
  let L := (rationalInstanceBits v).length
  let B := valuationBound L
  let v' : Fin (n * m) → Fin (n * m) → ℚ := cloneValues v
  have hB : (1 : ℚ) ≤ (B : ℚ) := by
    exact_mod_cast (show 1 ≤ B from Nat.one_le_pow L 2 (by decide))
  have hBpos : 0 < (B : ℚ) := by linarith
  have bitBound (i : Fin n) (g : Fin m) :
      (v i g).num.natAbs.size + (v i g).den.size ≤ L := by
    have hc (i : Fin n) : 0 ≤ ∑ g : Fin m, (rationalEntryBits (v i g)).length := Nat.zero_le _
    have ht := rationalEntryArithmeticBits_le_length (v i g)
    have hs := (Finset.single_le_sum (s := Finset.univ)
      (fun a _ => Nat.zero_le (rationalEntryBits (v i a)).length) (Finset.mem_univ g)).trans
        (Finset.single_le_sum (s := Finset.univ) (fun a _ => hc a) (Finset.mem_univ i))
    apply ht.trans (hs.trans _)
    dsimp [L, rationalInstanceBits]
    have htable : (rationalTableBits v).length =
        ∑ x, ∑ g, (rationalEntryBits (v x g)).length := rationalTableBits_length v
    simp only [List.length_append, htable]
    omega
  have hsize (i : Fin n) (g : Fin m) : (v i g).num.natAbs ≤ B ∧ (v i g).den ≤ B := by
    have hb := bitBound i g
    exact ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hclone (i g : Fin (n * m)) :
      (v' i g).num.natAbs ≤ B ∧ (v' i g).den ≤ B :=
    hsize ((cloneIndex n m).symm i).1 ((copyIndex n m).symm g).1
  have habs (i g : Fin (n * m)) : |v' i g| ≤ (B : ℚ) := by
    have hden : (1 : ℚ) ≤ ((v' i g).den : ℚ) := by
      exact_mod_cast (show 1 ≤ (v' i g).den from (v' i g).den_pos)
    have hd : (0 : ℚ) ≤ ((v' i g).den : ℚ) := by linarith
    have h := (div_le_self (abs_nonneg ((v' i g).num : ℚ)) hden)
    calc
      |v' i g| = |((v' i g).num : ℚ)| / ((v' i g).den : ℚ) := by
        conv_lhs => rw [← (v' i g).num_div_den]
        rw [abs_div, abs_of_nonneg hd]
      _ ≤ |((v' i g).num : ℚ)| := h
      _ = ((v' i g).num.natAbs : ℚ) := by simp
      _ ≤ (B : ℚ) := by exact_mod_cast (hclone i g).1
  have hρ : ratio L = 1 / (4 * (B : ℚ) ^ 4) := ratio_eq L
  have hρpos : 0 < ratio L := by rw [hρ]; positivity
  have hρlt : ratio L < 1 := by
    rw [hρ]
    apply (div_lt_iff₀ (by positivity)).mpr
    have hp := one_le_pow₀ hB (n := 4)
    linarith
  have hsepQ (i j g h : Fin (n * m)) (hgh : v' i g < v' i h) :
      ratio L * (v' j h - v' j g) < v' i h - v' i g := by
    have hGap := Lax109476Proofs.RationalReconstruction.rational_gap (v' i h) (v' i g)
      B (hclone i h).2 (hclone i g).2 (ne_of_gt hgh)
    rw [abs_of_pos (sub_pos.mpr hgh)] at hGap
    have hc : v' j h - v' j g ≤ 2 * (B : ℚ) := by
      linarith only [(abs_le.mp (habs j h)).2, (abs_le.mp (habs j g)).1]
    have hρB : ratio L * (2 * (B : ℚ)) = 1 / (2 * (B : ℚ) ^ 3) := by
      rw [hρ]
      field_simp
      ring
    have hstrict : (B : ℚ) ^ 2 < 2 * (B : ℚ) ^ 3 := by
      have hp := mul_pos (pow_pos hBpos 2) (show 0 < 2 * (B : ℚ) - 1 by linarith)
      nlinarith only [hp]
    exact ((mul_le_mul_of_nonneg_left hc hρpos.le).trans_eq hρB).trans_lt
      ((one_div_lt_one_div_of_lt (by positivity) hstrict).trans_le hGap)
  refine ⟨⟨by exact_mod_cast hρpos, by exact_mod_cast hρlt, ?_⟩, ?_, ?_⟩
  · intro i j g h hgh
    have hgh' : v' i g < v' i h := by
      change (v' i g : ℝ) < (v' i h : ℝ) at hgh
      exact_mod_cast hgh
    have ht := (Rat.cast_lt (K := ℝ)).mpr (hsepQ i j g h hgh')
    simpa only [Rat.cast_mul, Rat.cast_sub, v', L] using ht
  · intro i g
    have ht := (Rat.cast_le (K := ℝ)).mpr (habs i g)
    simpa only [Rat.cast_abs, Rat.cast_natCast, v', L, B] using ht
  · have hb : (0 : ℝ) < (valuationBound L : ℝ) := by exact_mod_cast (Nat.pow_pos (by decide : 0 < 2))
    have ht : 0 < ((n * m + 1 : ℕ) : ℝ) := by positivity
    simp only [priceLimit, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    exact mul_lt_mul_of_pos_right (by linarith only [ht]) hb

end FairDivision.FE.MixedManna.DivisibleMembership.Parameters
