import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.MeshProgramHeight
import Lax109476Proofs.RationalSizeBounds

/-! The polynomial-exponent Kuhn mesh gives an exact residual solution. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership.MeshBudget

open SquareUpdateWords
open Lax109476.LinearProgram Lax109476.RationalEncoding Lax759944.BinaryWordEncoding

theorem recoveryDenominator_size {m n : ℕ} (P : Program ℚ m n) :
    (recoveryDenominator P).size ≤ 64 * (bitSize (encodeProgram P) + 1) ^ 2 + 1 := by
  open Lax109476Proofs in
  let L := bitSize (encodeProgram P)
  let H := 2 ^ (2 * L)
  have hdim : m + n ≤ L := EncodingSize.dimension_bound P
  let Q := IntegerCertificates.coordinateCap m n H
  have hQ : Q.size ≤ 32 * (L + 1) ^ 2 :=
    RationalSizeBounds.certificate_cap_size (2 * (m + n) + 2) L (by omega)
  have hp : (Q ^ 2).size ≤ Q.size + Q.size := by
    simpa only [pow_two] using RationalSizeBounds.size_mul_le Q Q
  have hplus := RationalSizeBounds.size_add_one_le (Q ^ 2)
  change (Q ^ 2 + 1).size ≤ _
  change _ ≤ 64 * (L + 1) ^ 2 + 1
  omega

private theorem power_add (a b : ℕ) : (2 : ℝ) ^ a * 2 ^ b = 2 ^ (a + b) := (pow_add _ _ _).symm

private theorem power_le {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem power_pos (a : ℕ) : 0 < (2 : ℝ) ^ a := by positivity

private theorem numerator_bound (N L : ℕ) (hN : N ≤ L) (hL : 10 ≤ L) :
    let B := L + 1
    let P := (Parameters.priceLimit L N : ℝ)
    let d := (stateDimension N : ℝ)
    2 * P * d * (d + 1) * (1 + d * (4 * P * stateModulus N (Parameters.valuationBound L : ℝ))) ≤
      (2 : ℝ) ^ (32 * B) := by
  let B := L + 1
  let P := (Parameters.priceLimit L N : ℝ)
  let d := (stateDimension N : ℝ)
  let V := (Parameters.valuationBound L : ℝ)
  let M := stateModulus N V
  have hB : 11 ≤ B := by omega
  have hN' : (N : ℝ) ≤ B := by exact_mod_cast (show N ≤ B by omega)
  have hN1 : (N : ℝ) + 1 ≤ B := by exact_mod_cast (show N + 1 ≤ B by omega)
  have hRealB : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hExp : (B : ℝ) ≤ 2 ^ B := by
    exact_mod_cast (Nat.lt_two_pow_self (n := B)).le
  have hV : V ≤ 2 ^ B := by
    change ((2 ^ L : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact power_le (by omega)
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  have hP0 : 0 ≤ P := by dsimp [P, Parameters.priceLimit]; positivity
  have hP : P ≤ 2 ^ (3 * B) := by
    have hPdef : P = 8 * ((N : ℝ) + 1) * V := by
      dsimp [P, V, Parameters.priceLimit]
      push_cast
      rfl
    rw [hPdef]
    calc
      _ ≤ 8 * (2 : ℝ) ^ B * 2 ^ B := by gcongr; exact hN1.trans hExp
      _ = (2 : ℝ) ^ (3 + B + B) := by
        calc
          _ = (2 : ℝ) ^ (3 : ℕ) * 2 ^ B * 2 ^ B := by rw [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num]
          _ = _ := (congrArg (fun x : ℝ => x * 2 ^ B) (power_add 3 B)).trans (power_add (3 + B) B)
      _ ≤ _ := power_le (by omega)
  have hd : d + 1 ≤ 2 ^ (3 * B) := by
    have hdim : d + 1 ≤ 8 * (B : ℝ) ^ 2 := by
      dsimp only [d, stateDimension]
      push_cast
      have hsq := pow_le_pow_left₀ hn hN' 2
      nlinarith only [hsq, hN', hRealB, sq_nonneg ((B : ℝ) - 1)]
    calc
      _ ≤ 8 * (B : ℝ) ^ 2 := hdim
      _ ≤ 8 * ((2 : ℝ) ^ B) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ (3 + B * 2) := by
        have hpow := pow_mul (2 : ℝ) B 2
        rw [← hpow, ← show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num]
        exact power_add 3 (B * 2)
      _ ≤ _ := power_le (by omega)
  have hd' : d ≤ 2 ^ (3 * B) := (le_add_of_nonneg_right zero_le_one).trans hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hM : M ≤ 2 ^ (5 * B) := by
    have hlarge : (2 : ℝ) ^ B ≤ 2 ^ (3 * B + 2) := power_le (by omega)
    have hterm : 4 * (N : ℝ) ^ 2 * V ≤ 2 ^ (3 * B + 2) := by
      calc
        _ ≤ 4 * ((2 : ℝ) ^ B) ^ 2 * (2 : ℝ) ^ B := by gcongr; exact hN'.trans hExp
        _ = _ := by
          have hpow := pow_mul (2 : ℝ) B 2
          rw [← hpow, ← show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
          rw [power_add, power_add]
          congr 1
          omega
    have hthree : (3 : ℝ) ≤ 2 ^ (3 * B + 2) :=
      (show (3 : ℝ) ≤ 2 ^ (2 : ℕ) by norm_num).trans (power_le (by omega))
    have hnatural : (N : ℝ) ≤ 2 ^ (3 * B + 2) := (hN'.trans hExp).trans hlarge
    calc
      M ≤ 4 * (2 : ℝ) ^ (3 * B + 2) := by
        dsimp only [M, stateModulus]
        linarith only [hthree, hV.trans hlarge, hnatural, hterm]
      _ = (2 : ℝ) ^ (2 + (3 * B + 2)) := by
        rw [← show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
        exact power_add 2 (3 * B + 2)
      _ ≤ _ := power_le (by omega)
  have hM0 : 0 ≤ M := by dsimp only [M, stateModulus]; positivity
  have hInner : 1 + d * (4 * P * M) ≤ 2 ^ (12 * B) := by
    have hmain : d * (4 * P * M) ≤ 2 ^ (11 * B + 2) := by
      calc
        _ ≤ (2 : ℝ) ^ (3 * B) * (4 * 2 ^ (3 * B) * 2 ^ (5 * B)) := by gcongr
        _ = _ := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, power_add, power_add, power_add]
          congr 1
          omega
    calc
      _ ≤ 2 * (2 : ℝ) ^ (11 * B + 2) := by
        have hone : (1 : ℝ) ≤ 2 ^ (11 * B + 2) := one_le_pow₀ (by norm_num)
        linarith only [hone, hmain]
      _ = (2 : ℝ) ^ (1 + (11 * B + 2)) := by simpa only [pow_one] using power_add 1 (11 * B + 2)
      _ ≤ _ := power_le (by omega)
  change 2 * P * d * (d + 1) * (1 + d * (4 * P * M)) ≤ _
  calc
    _ ≤ 2 * (2 : ℝ) ^ (3 * B) * 2 ^ (3 * B) * 2 ^ (3 * B) * 2 ^ (12 * B) := by gcongr
    _ = (2 : ℝ) ^ (1 + 3 * B + 3 * B + 3 * B + 12 * B) := by
      simp only [pow_add, pow_one]
    _ ≤ _ := power_le (by omega)

private theorem strict_mesh {N L rows cols : ℕ} (hN : N ≤ L) (hL : 10 ≤ L)
    (P : Program ℚ rows cols) (hProgram : bitSize (encodeProgram P) ≤ 7000 * (L + 1) ^ 7) :
    let d := (stateDimension N : ℝ)
    let price := (Parameters.priceLimit L N : ℝ)
    2 * price * d * (d + 1) *
      (1 + d * (4 * price * stateModulus N (Parameters.valuationBound L : ℝ))) /
      ((2 ^ ((L + 1) ^ 24) : ℕ) : ℝ) < 1 / (recoveryDenominator P : ℝ) ^ 2 := by
  let B := L + 1
  let size := bitSize (encodeProgram P)
  let D := recoveryDenominator P
  let K : ℝ := 2 * (Parameters.priceLimit L N : ℝ) * (stateDimension N : ℝ) *
    ((stateDimension N : ℝ) + 1) * (1 + (stateDimension N : ℝ) *
    (4 * (Parameters.priceLimit L N : ℝ) * stateModulus N (Parameters.valuationBound L : ℝ)))
  have hB : 11 ≤ B := by omega
  have hB' : 1 ≤ B := by omega
  have h1 : 1 ≤ B ^ 7 := Nat.one_le_pow _ _ hB'
  have h2 : 1 ≤ (B ^ 7) ^ 2 := Nat.one_le_pow _ _ h1
  have hsize : size + 1 ≤ 7001 * B ^ 7 := by change size ≤ 7000 * B ^ 7 at hProgram; omega
  have hDen := recoveryDenominator_size P
  change D.size ≤ 64 * (size + 1) ^ 2 + 1 at hDen
  have hD : D.size ≤ 3200000000 * B ^ 14 := by
    have hpow := Nat.pow_le_pow_left hsize 2
    rw [show (7001 * B ^ 7) ^ 2 = 7001 ^ 2 * (B ^ 7) ^ 2 by ring] at hpow
    have hbase : (B ^ 7) ^ 2 = B ^ 14 := (pow_mul B 7 2).symm
    rw [← hbase]
    nlinarith only [hpow, hDen, h2]
  have hpow14 : B ≤ B ^ 14 := by simpa only [pow_one] using Nat.pow_le_pow_right hB' (by decide : 1 ≤ 14)
  have hfactor : 11 ^ 10 ≤ B ^ 10 := Nat.pow_le_pow_left hB 10
  have hstrict : 32 * B + D.size * 2 < B ^ 24 := by
    calc
      _ ≤ 6500000000 * B ^ 14 := by omega
      _ < (11 : ℕ) ^ 10 * B ^ 14 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ ≤ B ^ 10 * B ^ 14 := Nat.mul_le_mul_right _ hfactor
      _ = B ^ 24 := (pow_add B 10 14).symm
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    dsimp [D, recoveryDenominator, Lax109476Proofs.SolverOutputBounds.outputCap]
    positivity
  have hDreal : (D : ℝ) ≤ 2 ^ D.size := by exact_mod_cast (Nat.lt_size_self D).le
  have hMeshPos : (0 : ℝ) < ((2 ^ (B ^ 24) : ℕ) : ℝ) := by positivity
  have hnum : K ≤ 2 ^ (32 * B) := numerator_bound N L hN hL
  have hbound : K * (D : ℝ) ^ 2 < (2 : ℝ) ^ (B ^ 24) := by
    calc
      _ ≤ (2 : ℝ) ^ (32 * B) * ((2 : ℝ) ^ D.size) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ (32 * B + D.size * 2) := by rw [← pow_mul, power_add]
      _ < _ := pow_lt_pow_right₀ (by norm_num) hstrict
  apply (div_lt_div_iff₀ hMeshPos (by positivity : 0 < (D : ℝ) ^ 2)).2
  simpa only [one_mul, Nat.cast_pow, Nat.cast_ofNat] using hbound

theorem precision {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (v : Fin n → Fin m → ℚ) (a : PacketData (n * m))
    (hv : a.v = cloneValues v)
    (hδ : a.δ = Parameters.floor (rationalInstanceBits v).length (n * m))
    (hP : a.P = Parameters.priceLimit (rationalInstanceBits v).length (n * m)) :
    let L := (rationalInstanceBits v).length
    let d := (stateDimension (n * m) : ℝ)
    let mesh := (2 ^ ((L + 1) ^ 24) : ℕ)
    2 * (a.P : ℝ) * d * (d + 1) *
      (1 + d * (4 * (a.P : ℝ) * stateModulus (n * m) (Parameters.valuationBound L : ℝ))) /
      (mesh : ℝ) < 1 / (recoveryDenominator (BranchInstance.program a) : ℝ) ^ 2 := by
  obtain ⟨hN, hL, _⟩ := MeshProgramHeight.input_bounds hn hm v
  dsimp only
  rw [hP]
  exact strict_mesh hN hL (BranchInstance.program a) (MeshProgramHeight.program_bits hn hm v a hv hδ hP)

end FairDivision.FE.MixedManna.DivisibleMembership.MeshBudget
