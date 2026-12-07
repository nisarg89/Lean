import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScalingData
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalTableInputBits
import Lax109476Proofs.RationalSizeBounds

/-!
# Direct integer table from the product denominator

Each output entry uses one division of the shared product by its own
positive denominator and one signed multiplication. This agrees exactly
with the rational product-scaled table, whose Mathlib matrix denominator
is therefore one. A costed RAM producer can use the pinned Lax product
fold and these per-entry operations, without calculating a matrix LCM.

-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Executable integer entry after multiplying by the product denominator. -/
def fixedAgentProductIntegerValues {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : Fin n → Fin m → ℤ :=
  fun i g => (v i g).num *
    ((fixedAgentProductDenominator v / (v i g).den : ℕ) : ℤ)

/-- Every entry denominator divides their shared product. -/
theorem fixedAgentEntryDen_dvd_product {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) :
    (v i g).den ∣ fixedAgentProductDenominator v := by
  exact Lax109476Proofs.RationalSizeBounds.denominator_dvd
    (fun p : Fin n × Fin m => v p.1 p.2) (i, g)

/-- The directly computed integer entry is exactly the common product
scaling of its original rational value. -/
theorem fixedAgentProductScaledValues_eq_integer {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) :
    fixedAgentProductScaledValues v i g =
      (fixedAgentProductIntegerValues v i g : ℚ) := by
  simpa [fixedAgentProductScaledValues,
    fixedAgentProductIntegerValues,
    fixedAgentProductDenominator,
    Lax109476Proofs.RationalSizeBounds.clearedNumerator,
    Lax109476Proofs.RationalSizeBounds.commonDenominator] using
      (Lax109476Proofs.RationalSizeBounds.clearedNumerator_cast
        (fun p : Fin n × Fin m => v p.1 p.2) (i, g)).symm

/-- The rational product-scaled valuation matrix consists entirely of
integer casts, including in the empty-table case. -/
theorem fixedAgentProductScaledValues_eq_cast {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    fixedAgentProductScaledValues v =
      fun i g => (fixedAgentProductIntegerValues v i g : ℚ) := by
  funext i g
  exact fixedAgentProductScaledValues_eq_integer v i g

/-- Mathlib's matrix denominator of the product-scaled table is one. -/
theorem fixedAgentProductScaledValues_den_one {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    rationalTableDen (fixedAgentProductScaledValues v) = 1 := by
  rw [fixedAgentProductScaledValues_eq_cast v]
  exact Matrix.den_map_intCast (fixedAgentProductIntegerValues v)

/-- Clearing denominators a second time is an identity on the already
integerized product-scaled table. This is the key bridge from the existing
correctness proof to a product-only executable preprocessor. -/
theorem fixedAgentProductScaledValues_num_eq {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    rationalTableNum (fixedAgentProductScaledValues v) =
      fixedAgentProductIntegerValues v := by
  rw [fixedAgentProductScaledValues_eq_cast v]
  exact Matrix.num_map_intCast (fixedAgentProductIntegerValues v)

/-- The product denominator's binary length is bounded by the original
rational entrywise input size. -/
theorem fixedAgentProductDenominator_bits_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    Nat.size (fixedAgentProductDenominator v) ≤
      1 + rationalTableInputBits v := by
  have h := natSize_finset_prod_le_one_add_sum
    (Finset.univ : Finset (Fin n × Fin m))
    (fun p => (v p.1 p.2).den)
  have hsum :
      (∑ p : Fin n × Fin m, Nat.size (v p.1 p.2).den) ≤
        rationalTableInputBits v := by
    unfold rationalTableInputBits
    apply Finset.sum_le_sum
    intro p _
    omega
  unfold fixedAgentProductDenominator
  omega

/-- Each directly scaled integer entry has a short binary encoding. -/
theorem fixedAgentProductIntegerValues_bits_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) :
    Nat.size (fixedAgentProductIntegerValues v i g).natAbs ≤
      1 + 2 * rationalTableInputBits v := by
  let D := fixedAgentProductDenominator v
  let q := v i g
  have hquot : D / q.den ≤ D := Nat.div_le_self _ _
  have hbits := fixedAgentProductDenominator_bits_le v
  have hmul := natSize_mul_le q.num.natAbs (D / q.den)
  have hnumBits : Nat.size q.num.natAbs ≤ rationalTableInputBits v := by
    unfold rationalTableInputBits
    have hs := Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin n × Fin m)))
      (f := fun p : Fin n × Fin m =>
        Nat.size (v p.1 p.2).num.natAbs +
          Nat.size (v p.1 p.2).den)
      (fun p _ => Nat.zero_le _)
      (Finset.mem_univ (i, g))
    dsimp [q] at *
    omega
  have hquotBits : Nat.size (D / q.den) ≤ Nat.size D :=
    Nat.size_le_size hquot
  have hMagnitude : (fixedAgentProductIntegerValues v i g).natAbs =
      q.num.natAbs * (D / q.den) := by
    change (q.num * ((D / q.den : ℕ) : ℤ)).natAbs = _
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [hMagnitude]
  calc
    Nat.size (q.num.natAbs * (D / q.den)) ≤
        Nat.size q.num.natAbs + Nat.size (D / q.den) := hmul
    _ ≤ rationalTableInputBits v + (1 + rationalTableInputBits v) :=
      Nat.add_le_add hnumBits (hquotBits.trans hbits)
    _ = 1 + 2 * rationalTableInputBits v := by omega

end FairDivision.FE
