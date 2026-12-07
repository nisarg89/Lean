import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

/-! A single reciprocal of a large integer avoids roots of any integer polynomial
whose nonzero leading coefficient has smaller magnitude. -/

set_option autoImplicit false

namespace FairDivision.Optimization.ReciprocalIntegerRoot

theorem reciprocal_not_root (P : Polynomial ℤ) (hP : P ≠ 0) (Q : ℕ)
    (hQ : P.leadingCoeff.natAbs < Q) : Polynomial.aeval (1/(Q:ℚ)) P ≠ 0 := by
  intro hz
  let x : ℚ := 1/(Q:ℚ)
  let d : ℤ := IsFractionRing.den ℤ x
  let z : ℤ := IsFractionRing.num ℤ x
  have hd : d ∣ P.leadingCoeff := den_dvd_of_is_root hz
  have hrepr := (IsFractionRing.num_mul_den_eq_num_iff_eq (A:=ℤ) (x:=x) (y:=x)).mpr rfl
  change (1/(Q:ℚ))*(d:ℚ) = (z:ℚ) at hrepr
  have hn : (Q:ℚ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  field_simp [hn] at hrepr
  have hz' : d = (Q:ℤ)*z := by exact_mod_cast (by linarith only [hrepr] : (d:ℚ) = (Q:ℚ)*(z:ℚ))
  have hqd : (Q:ℤ) ∣ d := ⟨z,hz'⟩
  obtain ⟨a,ha⟩ := hqd.trans hd
  have hq' : Q ∣ P.leadingCoeff.natAbs := ⟨a.natAbs,by simp [ha,Int.natAbs_mul]⟩
  have hpos : 0 < P.leadingCoeff.natAbs := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  exact (Nat.not_le_of_gt hQ) (Nat.le_of_dvd hpos hq')

end FairDivision.Optimization.ReciprocalIntegerRoot
