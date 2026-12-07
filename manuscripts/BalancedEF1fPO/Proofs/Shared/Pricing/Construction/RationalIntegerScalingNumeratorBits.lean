import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalIntegerScalingBits

/-!
# Numerator size after clearing rational table denominators

For each entry, Mathlib's integerized numerator equals the input numerator
multiplied by the quotient of the common denominator by that entry's own
denominator. Hence its bit length is controlled by the common denominator
length and the original numerator length.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The integerized entry uses the exact quotient of its denominator in the
common matrix denominator. -/
theorem rationalTableNum_eq_num_mul_factor {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m)
    (k : ℕ) (hk : rationalTableDen v = (v i g).den * k) :
    rationalTableNum v i g = (v i g).num * (k : ℤ) := by
  change (((rationalTableDen v : ℚ) * v i g).num) = _
  rw [hk]
  have hq : (((((v i g).den * k : ℕ) : ℚ) * v i g)) =
      (((v i g).num * (k : ℤ) : ℤ) : ℚ) := by
    calc
      ((((v i g).den * k : ℕ) : ℚ) * v i g) =
          (k : ℚ) * (v i g * ((v i g).den : ℚ)) := by
        push_cast
        ring
      _ = (((v i g).num * (k : ℤ) : ℤ) : ℚ) := by
        rw [Rat.mul_den_eq_num]
        push_cast
        ring
  rw [hq, Rat.num_intCast]

/-- The magnitude of an integerized value is at most the common denominator
times the magnitude of its original rational numerator. -/
theorem rationalTableNum_natAbs_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) :
    (rationalTableNum v i g).natAbs ≤
      rationalTableDen v * (v i g).num.natAbs := by
  have hdiv : (v i g).den ∣ rationalTableDen v :=
    (Matrix.den_dvd_iff.mp (dvd_refl
      (Matrix.den (v : Matrix (Fin n) (Fin m) ℚ)))) i g
  obtain ⟨k, hk⟩ := hdiv
  have hD : rationalTableDen v = (v i g).den * k := hk
  have hkle : k ≤ rationalTableDen v := by
    rw [hD]
    simpa using Nat.mul_le_mul_right k (v i g).den_pos
  rw [rationalTableNum_eq_num_mul_factor v i g k hD]
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  calc
    (v i g).num.natAbs * k ≤
        (v i g).num.natAbs * rationalTableDen v :=
      Nat.mul_le_mul_left _ hkle
    _ = rationalTableDen v * (v i g).num.natAbs := Nat.mul_comm _ _

/-- Each integerized numerator needs at most the bits of the common
denominator plus the bits of the input numerator. -/
theorem natSize_rationalTableNum_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) :
    Nat.size (rationalTableNum v i g).natAbs ≤
      Nat.size (rationalTableDen v) + Nat.size (v i g).num.natAbs := by
  calc
    Nat.size (rationalTableNum v i g).natAbs ≤
        Nat.size (rationalTableDen v * (v i g).num.natAbs) :=
      Nat.size_le_size (rationalTableNum_natAbs_le v i g)
    _ ≤ Nat.size (rationalTableDen v) +
          Nat.size (v i g).num.natAbs := natSize_mul_le _ _

end FairDivision.FE
