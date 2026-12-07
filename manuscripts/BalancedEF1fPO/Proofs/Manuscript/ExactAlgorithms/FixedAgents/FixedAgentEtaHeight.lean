import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentParameterBits
import Lax109476Proofs.RationalArithmeticBounds
import Mathlib.Tactic

/-!
# Height of the fixed-agent perturbation radius

The explicit FE radius is a rational minimum of two short expressions.
This arithmetic lemma bounds its numerator and denominator from a common
bound on the dimensions, value magnitude, and Gram denominator. It is

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476Proofs.RationalArithmeticBounds

private theorem fixedAgentHeight_one : Height (1 : ℚ) 1 := by
  exact height_nat 1 1 le_rfl le_rfl

private theorem fixedAgentHeight_two : Height (2 : ℚ) 2 := by
  exact height_nat 2 2 le_rfl (by omega)

private theorem fixedAgentHeight_four : Height (4 : ℚ) 4 := by
  exact height_nat 4 4 le_rfl (by omega)

private theorem fixedAgentHeight_eight : Height (8 : ℚ) 8 := by
  exact height_nat 8 8 le_rfl (by omega)

private theorem fixedAgentHeight_sixteen : Height (16 : ℚ) 16 := by
  exact height_nat 16 16 le_rfl (by omega)

private theorem fixedAgentHeight_quarter : Height (1 / 4 : ℚ) 4 := by
  norm_num [Height]

private theorem fixedAgentHeight_min (q r : ℚ) (B C : ℕ)
    (hq : Height q B) (hr : Height r C) :
    Height (min q r) (max B C) := by
  rcases le_total q r with h | h
  · rw [min_eq_left h]
    exact height_mono q hq (le_max_left B C)
  · rw [min_eq_right h]
    exact height_mono r hr (le_max_right B C)

/-- A deliberately coarse explicit height envelope for the radius. The
single input `U` bounds the natural parameters, including the Gram
integer; later bit lemmas bound `U` from the original rational input. -/
theorem fixedAgentEtaQ_height_of_commonBound
    (n m V U : ℕ) (hU : 4 ≤ U)
    (hn : n ≤ U) (hm : m ≤ U) (hV : V ≤ U)
    (hD : fixedAgentGramD n m V ≤ U) :
    Height (fixedAgentEtaQ n m V) (131072 * U ^ 7) := by
  have hU1 : 1 ≤ U := by omega
  have hnQ : Height (n : ℚ) U := height_nat n U hn hU1
  have hmQ : Height (m : ℚ) U := height_nat m U hm hU1
  have hVQ : Height (V : ℚ) U := height_nat V U hV hU1
  have hDQ : Height (fixedAgentGramD n m V : ℚ) U :=
    height_nat _ U hD hU1
  have hm1 : Height ((m : ℚ) + 1) (2 * U) := by
    simpa using height_add (m : ℚ) 1 U 1 hmQ fixedAgentHeight_one
  have hV1 : Height ((V : ℚ) + 1) (2 * U) := by
    simpa using height_add (V : ℚ) 1 U 1 hVQ fixedAgentHeight_one
  have hnm : Height ((n : ℚ) * (m : ℚ)) (U ^ 2) := by
    convert height_mul (n : ℚ) (m : ℚ) U U hnQ hmQ using 1 <;> ring
  have hnmV : Height
      ((n : ℚ) * (m : ℚ) * ((V : ℚ) + 1))
      (2 * U ^ 3) := by
    convert height_mul ((n : ℚ) * (m : ℚ)) ((V : ℚ) + 1)
      (U ^ 2) (2 * U) hnm hV1 using 1 <;> ring
  have h2n : Height (2 * (n : ℚ)) (2 * U) := by
    convert height_mul (2 : ℚ) (n : ℚ) 2 U
      fixedAgentHeight_two hnQ using 1 <;> ring
  have h2n4 : Height (2 * (n : ℚ) + 4) (16 * U) := by
    convert height_add (2 * (n : ℚ)) 4 (2 * U) 4
      h2n fixedAgentHeight_four using 1 <;> ring
  have hprod : Height
      ((2 * (n : ℚ) + 4) *
        ((n : ℚ) * (m : ℚ) * ((V : ℚ) + 1)))
      (32 * U ^ 4) := by
    convert height_mul (2 * (n : ℚ) + 4)
      ((n : ℚ) * (m : ℚ) * ((V : ℚ) + 1))
      (16 * U) (2 * U ^ 3) h2n4 hnmV using 1 <;> ring
  have hbase0 : Height
      ((1 / 4 : ℚ) + (2 * (n : ℚ) + 4) *
        ((n : ℚ) * (m : ℚ) * ((V : ℚ) + 1)))
      (256 * U ^ 4) := by
    convert height_add (1 / 4 : ℚ)
      ((2 * (n : ℚ) + 4) *
        ((n : ℚ) * (m : ℚ) * ((V : ℚ) + 1)))
      4 (32 * U ^ 4) fixedAgentHeight_quarter hprod
      using 1 <;> ring
  have hbase : Height
      ((1 / 4 : ℚ) + (2 * (n : ℚ) + 4) *
        ((n : ℚ) * (m : ℚ) * ((V : ℚ) + 1)) + 1)
      (512 * U ^ 4) := by
    convert height_add _ 1 (256 * U ^ 4) 1
      hbase0 fixedAgentHeight_one using 1 <;> ring
  have h4n : Height (4 * (n : ℚ)) (4 * U) := by
    convert height_mul (4 : ℚ) (n : ℚ) 4 U
      fixedAgentHeight_four hnQ using 1 <;> ring
  have hdenRho : Height
      (4 * (n : ℚ) *
        ((1 / 4 : ℚ) + (2 * (n : ℚ) + 4) *
          ((n : ℚ) * (m : ℚ) * ((V : ℚ) + 1)) + 1))
      (2048 * U ^ 5) := by
    convert height_mul (4 * (n : ℚ)) _
      (4 * U) (512 * U ^ 4) h4n hbase using 1 <;> ring
  have hrho : Height (fixedAgentRhoQ n m V) (8192 * U ^ 5) := by
    have hCap : 4 * (2048 * U ^ 5) = 8192 * U ^ 5 := by ring
    simpa only [fixedAgentRhoQ, hCap] using
      height_div (1 / 4 : ℚ) _ 4 (2048 * U ^ 5)
        fixedAgentHeight_quarter hdenRho
  have h16m : Height (16 * ((m : ℚ) + 1)) (32 * U) := by
    convert height_mul (16 : ℚ) ((m : ℚ) + 1)
      16 (2 * U) fixedAgentHeight_sixteen hm1 using 1 <;> ring
  have hfirst : Height (1 / (16 * ((m : ℚ) + 1)))
      (32 * U) := by
    simpa using height_div (1 : ℚ) _ 1 (32 * U)
      fixedAgentHeight_one h16m
  have h8m : Height (8 * ((m : ℚ) + 1)) (16 * U) := by
    convert height_mul (8 : ℚ) ((m : ℚ) + 1)
      8 (2 * U) fixedAgentHeight_eight hm1 using 1 <;> ring
  have hdenEta : Height
      (8 * ((m : ℚ) + 1) * (fixedAgentGramD n m V : ℚ))
      (16 * U ^ 2) := by
    convert height_mul (8 * ((m : ℚ) + 1))
      (fixedAgentGramD n m V : ℚ) (16 * U) U
      h8m hDQ using 1 <;> ring
  have hsecond : Height
      (fixedAgentRhoQ n m V /
        (8 * ((m : ℚ) + 1) * (fixedAgentGramD n m V : ℚ)))
      (131072 * U ^ 7) := by
    convert height_div (fixedAgentRhoQ n m V) _
      (8192 * U ^ 5) (16 * U ^ 2) hrho hdenEta
      using 1 <;> ring
  have hmin := fixedAgentHeight_min _ _
    (32 * U) (131072 * U ^ 7) hfirst hsecond
  have hU6 : 1 ≤ U ^ 6 := Nat.one_le_pow 6 U hU1
  have hU7 : U ≤ U ^ 7 := by
    calc
      U = U * 1 := by omega
      _ ≤ U * U ^ 6 := Nat.mul_le_mul_left U hU6
      _ = U ^ 7 := by ring
  have hcap : 32 * U ≤ 131072 * U ^ 7 :=
    (Nat.mul_le_mul_left 32 hU7).trans
      (Nat.mul_le_mul_right (U ^ 7) (by omega : 32 ≤ 131072))
  simpa only [fixedAgentEtaQ, max_eq_right hcap] using hmin

/-- The registered rational encoding of the explicit radius has at most
this many bits. The separate Gram bound controls the value of `U`. -/
theorem fixedAgentEtaQ_encoding_bits_of_commonBound
    (n m V U : ℕ) (hU : 4 ≤ U)
    (hn : n ≤ U) (hm : m ≤ U) (hV : V ≤ U)
    (hD : fixedAgentGramD n m V ≤ U) :
    Lax759944.BinaryWordEncoding.bitSize
      (Lax109476.RationalEncoding.encodeRational
        (fixedAgentEtaQ n m V)) ≤
      4 + 2 * (131072 * U ^ 7).size := by
  exact height_encoding _ _
    (fixedAgentEtaQ_height_of_commonBound n m V U
      hU hn hm hV hD)

/-- A linear bit cap in the binary length of the common bound. -/
theorem fixedAgentEtaQ_encoding_bits_le_commonSize
    (n m V U : ℕ) (hU : 4 ≤ U)
    (hn : n ≤ U) (hm : m ≤ U) (hV : V ≤ U)
    (hD : fixedAgentGramD n m V ≤ U) :
    Lax759944.BinaryWordEncoding.bitSize
      (Lax109476.RationalEncoding.encodeRational
        (fixedAgentEtaQ n m V)) ≤
      42 + 14 * Nat.size U := by
  have henc := fixedAgentEtaQ_encoding_bits_of_commonBound
    n m V U hU hn hm hV hD
  have hmul := Lax109476Proofs.RationalSizeBounds.size_mul_le
    131072 (U ^ 7)
  have hpow := Lax109476Proofs.RationalSizeBounds.size_pow_le U 7
  have hconst : Nat.size 131072 = 18 := by decide
  omega

end FairDivision.FE
