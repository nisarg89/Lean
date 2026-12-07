import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPConcreteMaskOperandHeight
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPNumberedSlackIdentity
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPTightMaskOneRowRAM
import Mathlib.Tactic

/-!
# Polynomial word cap for every FE active-mask row comparison

The canonical row slack is the sum of two rational operands of common
height. Its numerator and denominator have height at most twice the
square of that cap. One input-independent arithmetic word bound then
covers every exact threshold cross product and its denominator read.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPConcreteMaskWordCap

open FairDivision.FE
open Lax109476Proofs.RationalArithmeticBounds

private def M (H X : ℕ) :=
  SpernerQPConcreteMaskOperandHeight.operandCap H X

/-- Uniform height for every exact slack at the canonical point. -/
theorem slack_height (q : SpernerQPPaddedKKTQuery)
    (H X : ℕ) (hH : 1 ≤ H) (hX : 1 ≤ X)
    (hn : q.n ≤ H) (hm : q.m ≤ H)
    (hv : ∀ i g, Height (q.v i g) H)
    (hρ : Height q.rho H) (hM₀ : Height q.M₀ H)
    (hlam : Height q.lam H)
    (hw : ∀ i, Height (q.w i) H)
    (hxi : ∀ i, Height (q.x.xi i) X)
    (hp : ∀ g, Height (q.x.price g) X)
    (i : Fin (spernerQPRowCount q.n q.m)) :
    Height (SpernerQPTightMaskOneRowRAM.slack q i)
      (2 * M H X ^ 2) := by
  have hval := SpernerQPConcreteMaskOperandHeight.row_value_height
    q H X hH hX hxi hp i
  have hb := SpernerQPConcreteMaskOperandHeight.upper_rhs_height
    q H X hH hX hn hm hv hρ hM₀ hlam hw i
  have hsum := height_add
    (spernerQPRowValueByKind q.x
      (SpernerQPBaseRowKindRAM.baseKind q.n q.m i.val)
      (SpernerQPBaseRowKindRAM.baseLocal q.n q.m i.val))
    (spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w i.val)
    (M H X) (M H X) hval hb
  rw [SpernerQPNumberedSlackIdentity.row_value_add_upper_rhs_eq_slack]
    at hsum
  simpa only [M, Nat.mul_assoc, pow_two] using hsum

/-- One explicit word cap entails the three mask-comparator numerical
guards and the rational-addition guard. -/
theorem mask_word_guards (q : SpernerQPPaddedKKTQuery)
    (H X B : ℕ) (hH : 1 ≤ H) (hX : 1 ≤ X)
    (hn : q.n ≤ H) (hm : q.m ≤ H)
    (hv : ∀ i g, Height (q.v i g) H)
    (hρ : Height q.rho H) (hM₀ : Height q.M₀ H)
    (hlam : Height q.lam H)
    (hw : ∀ i, Height (q.w i) H)
    (hxi : ∀ i, Height (q.x.xi i) X)
    (hp : ∀ g, Height (q.x.price g) X)
    (hD : 0 < q.D) (hC : 0 < q.C)
    (hBig :
      2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
        (2 * M H X ^ 2 + 1) + 3 < B) :
    (2 * M H X ^ 2 + 3 < B) ∧
    (∀ i : Fin (spernerQPRowCount q.n q.m),
      2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
        ((SpernerQPTightMaskOneRowRAM.slack q i).num.natAbs + 1) +
        3 < B) ∧
    (∀ i : Fin (spernerQPRowCount q.n q.m),
      (SpernerQPTightMaskOneRowRAM.slack q i).den < B) := by
  let s := SpernerQPSlackThresholdCompareRAM.scale q.D q.C
  have hs : 1 ≤ s := by
    dsimp [s, SpernerQPSlackThresholdCompareRAM.scale]
    have hp := Nat.mul_pos (pow_pos hD 2) hC
    omega
  have hs2 : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs
  have hfactor : 1 ≤ 2 * s ^ 2 := by omega
  have hcap : 2 * M H X ^ 2 + 3 < B := by
    have hm : 2 * M H X ^ 2 + 1 ≤
        2 * s ^ 2 * (2 * M H X ^ 2 + 1) := by
      simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right (2 * M H X ^ 2 + 1) hfactor
    dsimp [s] at hm
    omega
  refine ⟨hcap, ?_, ?_⟩
  · intro i
    have hslack := slack_height q H X hH hX hn hm
      hv hρ hM₀ hlam hw hxi hp i
    have hnum :
        (SpernerQPTightMaskOneRowRAM.slack q i).num.natAbs + 1 ≤
          2 * M H X ^ 2 + 1 := Nat.add_le_add_right hslack.1 1
    have hmul := Nat.mul_le_mul_left (2 * s ^ 2) hnum
    dsimp [s] at hmul
    omega
  · intro i
    have hslack := slack_height q H X hH hX hn hm
      hv hρ hM₀ hlam hw hxi hp i
    exact hslack.2.trans_lt (by omega)


/-- The total query grammar allows zero caps. A separate small-word
premise handles that branch; the large cross-product premise is needed
only when both caps are positive. -/
theorem total_mask_word_guards (q : SpernerQPPaddedKKTQuery)
    (H X B : ℕ) (hH : 1 ≤ H) (hX : 1 ≤ X)
    (hn : q.n ≤ H) (hm : q.m ≤ H)
    (hv : ∀ i g, Height (q.v i g) H)
    (hρ : Height q.rho H) (hM₀ : Height q.M₀ H)
    (hlam : Height q.lam H)
    (hw : ∀ i, Height (q.w i) H)
    (hxi : ∀ i, Height (q.x.xi i) X)
    (hp : ∀ g, Height (q.x.price g) X)
    (hAdd : 2 * M H X ^ 2 + 3 < B)
    (hCross : 0 < q.D → 0 < q.C →
      2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
        (2 * M H X ^ 2 + 1) + 3 < B) :
    (∀ i : Fin (spernerQPRowCount q.n q.m),
      (SpernerQPTightMaskOneRowRAM.slack q i).num.natAbs < B) ∧
    (∀ i : Fin (spernerQPRowCount q.n q.m),
      (SpernerQPTightMaskOneRowRAM.slack q i).den < B) ∧
    (0 < q.D → 0 < q.C →
      ∀ i : Fin (spernerQPRowCount q.n q.m),
        2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
          ((SpernerQPTightMaskOneRowRAM.slack q i).num.natAbs + 1) +
          3 < B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hs := slack_height q H X hH hX hn hm hv hρ hM₀
      hlam hw hxi hp i
    exact hs.1.trans_lt (by omega)
  · intro i
    have hs := slack_height q H X hH hX hn hm hv hρ hM₀
      hlam hw hxi hp i
    exact hs.2.trans_lt (by omega)
  · intro hD hC i
    have hs := slack_height q H X hH hX hn hm hv hρ hM₀
      hlam hw hxi hp i
    have hnum :
        (SpernerQPTightMaskOneRowRAM.slack q i).num.natAbs + 1 ≤
          2 * M H X ^ 2 + 1 := Nat.add_le_add_right hs.1 1
    have hmul := Nat.mul_le_mul_left
      (2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2)
      hnum
    exact (Nat.add_le_add_right hmul 3).trans_lt (hCross hD hC)

end FairDivision.FE.SpernerQPConcreteMaskWordCap
