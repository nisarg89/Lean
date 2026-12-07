import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPDetectedTightMask
import Lax109476Proofs.RamRational
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Direct rational slack comparison with the FE active-set threshold

For `T = D²C`, a nonnegative canonical rational `n/d` is at most
`1/(2T²)` exactly when `2T²n ≤ d`. A negative slack always passes.
The fixed IMP+ command performs this integer comparison directly, without
constructing or reducing a separate threshold rational.


-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FairDivision.FE.SpernerQPSlackThresholdCompareRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE

def scale (D C : ℕ) : ℕ := D ^ 2 * C

def threshold (D C : ℕ) : ℚ :=
  ((1 : ℚ) / ((scale D C : ℕ) : ℚ) ^ 2) / 2

theorem fraction_le_threshold_iff
    (D C s n d : ℕ) (hD : 0 < D) (hC : 0 < C)
    (hd : 0 < d) :
    fractionValue s n d ≤ threshold D C ↔
      s = 1 ∨ 2 * (scale D C) ^ 2 * n ≤ d := by
  have hT : 0 < scale D C := by
    exact Nat.mul_pos (pow_pos hD 2) hC
  have hTQ : (0 : ℚ) < (scale D C : ℕ) := by
    exact_mod_cast hT
  have hdenQ : (0 : ℚ) < d := by
    exact_mod_cast hd
  have hscaleQ : (0 : ℚ) < (2 * (scale D C) ^ 2 : ℕ) := by
    exact_mod_cast (Nat.mul_pos (by omega : 0 < 2)
      (pow_pos hT 2))
  have hthreshold : threshold D C =
      (1 : ℚ) / ((2 * (scale D C) ^ 2 : ℕ) : ℚ) := by
    dsimp [threshold]
    have hne : ((scale D C : ℕ) : ℚ) ≠ 0 := ne_of_gt hTQ
    push_cast
    field_simp [hne]
    try ring
  rw [hthreshold]
  by_cases hs : s = 1
  · have hnonneg : 0 ≤ (1 : ℚ) / ((2 * scale D C ^ 2 : ℕ) : ℚ) := by positivity
    have hnonpos : fractionValue s n d ≤ 0 := by
      simp only [fractionValue, if_pos hs]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Nat.cast_nonneg n)) (Nat.cast_nonneg d)
    exact iff_of_true (hnonpos.trans hnonneg) (Or.inl hs)
  · simp only [fractionValue, if_neg hs, hs, false_or]
    constructor
    · intro h
      have hc : (n : ℚ) *
          ((2 * (scale D C) ^ 2 : ℕ) : ℚ) ≤ (d : ℚ) := by
        have hh := (div_le_div_iff₀ hdenQ hscaleQ).mp h
        simpa using hh
      have hnat : n * (2 * scale D C ^ 2) ≤ d := by exact_mod_cast hc
      simpa only [Nat.mul_comm n] using hnat
    · intro h
      apply (div_le_div_iff₀ hdenQ hscaleQ).mpr
      have hc : (n : ℚ) *
          ((2 * (scale D C) ^ 2 : ℕ) : ℚ) ≤ (d : ℚ) := by
        have hnat : n * (2 * scale D C ^ 2) ≤ d := by
          simpa only [Nat.mul_comm n] using h
        exact_mod_cast hnat
      simpa using hc

/-- The final Boolean test on the canonical rational in `rat.*`. -/
def compareSlack : Com :=
  .seq (.assign "mask.square" (.mul (.var "fe.D") (.var "fe.D"))) <|
  .seq (.assign "mask.scale" (.mul (.var "mask.square") (.var "fe.C"))) <|
  .seq (.assign "mask.scale2" (.mul (.var "mask.scale") (.var "mask.scale"))) <|
  .seq (.assign "mask.twice" (.mul (.lit 2) (.var "mask.scale2"))) <|
  .seq (.assign "mask.cross" (.mul (.var "mask.twice") (.var "rat.n"))) <|
  .ite (.eq (.var "rat.s") (.lit 1)) (.assign "mask.bit" (.lit 1)) <|
    .ite (.lt (.var "rat.d") (.var "mask.cross"))
      (.assign "mask.bit" (.lit 0)) (.assign "mask.bit" (.lit 1))

theorem compareSlack_spec (B D C : ℕ) (q : ℚ)
    (hD : 0 < D) (hC : 0 < C)
    (hguard : 2 * (scale D C) ^ 2 *
      (q.num.natAbs + 1) + 3 < B)
    (hden : q.den < B) :
    Spec B
      (fun σ => σ.vars "fe.D" = D ∧
        σ.vars "fe.C" = C ∧ FractionOutput q σ)
      compareSlack
      (fun _ τ => τ.vars "mask.bit" ≤ 1 ∧
        (τ.vars "mask.bit" = 1 ↔ q ≤ threshold D C) ∧
        τ.vars "fe.D" = D ∧ τ.vars "fe.C" = C)
      60 := by
  have hT : 0 < scale D C :=
    Nat.mul_pos (pow_pos hD 2) hC
  have hDOne : 1 ≤ D := hD
  have hCOne : 1 ≤ C := hC
  have hTOne : 1 ≤ scale D C := hT
  have hDT : D ≤ scale D C := by
    have h := Nat.mul_le_mul_left (D ^ 2) hCOne
    dsimp only [scale]
    nlinarith [Nat.le_mul_self D]
  have hCT : C ≤ scale D C := by
    have h := Nat.mul_le_mul_right C
      (show 1 ≤ D ^ 2 from one_le_pow₀ hDOne)
    simpa only [scale, one_mul] using h
  have hTwice : 1 ≤ 2 * scale D C ^ 2 :=
    Nat.mul_pos (by decide : 0 < 2) (pow_pos hT 2)
  have htwiceB : 2 * scale D C ^ 2 < B := by
    have h := Nat.mul_le_mul_left (2 * scale D C ^ 2)
      (show 1 ≤ q.num.natAbs + 1 by omega)
    nlinarith [hguard]
  have hscale2B : scale D C ^ 2 < B := by omega
  have hscaleB : scale D C < B := by
    nlinarith [Nat.le_mul_self (scale D C)]
  have hD_B : D < B := hDT.trans_lt hscaleB
  have hC_B : C < B := hCT.trans_lt hscaleB
  have h1 : 1 < B := by omega
  have h2 : 2 < B := by omega
  rintro σ ⟨hσD, hσC, hq, hn, hd, hs⟩
  have hnumB : q.num.natAbs < B := by
    have h := Nat.mul_le_mul_right (q.num.natAbs + 1) hTwice
    nlinarith [hguard]
  have hsB : σ.vars "rat.s" < B := hs.trans_lt h1
  have hsquareB : D * D < B := by
    have h := Nat.mul_le_mul_left (D ^ 2) hCOne
    dsimp only [scale] at hscaleB
    nlinarith
  have hcrossB : 2 * scale D C ^ 2 * q.num.natAbs < B := by
    nlinarith [hguard]
  have hcriterion := fraction_le_threshold_iff
    D C (σ.vars "rat.s") (σ.vars "rat.n")
    (σ.vars "rat.d") hD hC (by rw [hd]; exact q.den_pos)
  rw [hq] at hcriterion
  run_vcg
  all_goals simp_all [compareSlack, scale, Env.setVar,
    Bop.apply_mul, fraction_le_threshold_iff]
  all_goals ring_nf at *
  all_goals omega

end FairDivision.FE.SpernerQPSlackThresholdCompareRAM
