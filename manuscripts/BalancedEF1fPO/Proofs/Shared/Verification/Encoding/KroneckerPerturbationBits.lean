import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.KroneckerPerturbation
import Lax109476Proofs.RationalArithmeticBounds

/-! Binary widths of the base and of each output of the row-coded perturbation. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.KroneckerPerturbation
open FairDivision.Optimization.RowKroneckerCode
open Lax109476Proofs.RationalArithmeticBounds Lax109476Proofs.RationalSizeBounds
open Lax759944.BinaryWordEncoding Lax109476.RationalEncoding

def baseWidth (n V : ℕ) (σ : ℚ) : ℕ := 20+2*σ.den.size+4*n*(6+n.size+V.size)

theorem denominator_size (n V : ℕ) (σ : ℚ) : (denominator n V σ).size ≤ baseWidth n V σ := by
  let A := (2*n+1)^(2*n)
  let D := (V+1)^(2*n)
  let C := coefficientCap n V
  have hTwo : Nat.size 2 = 2 := by decide
  have h₁ := size_mul_le 2 n
  have h₂ := size_add_one_le (2*n)
  have h₃ := size_add_one_le V
  have ha : A.size ≤ (2*n)*(3+n.size)+1 := by
    apply (size_pow_le _ _).trans
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
  have hd : D.size ≤ (2*n)*(1+V.size)+1 := by
    apply (size_pow_le _ _).trans
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1
  have h₄ := size_mul_le 2 A
  have h₅ := size_mul_le (2*A) D
  have hC : C.size ≤ 4+2*n*(4+n.size+V.size) := by
    change (2*A*D).size ≤ _
    nlinarith only [ha,hd,h₄,h₅,hTwo]
  have h₆ := size_add_le C σ.den
  have h₇ := size_pow_le 2 (C+σ.den).size
  rw [hTwo] at h₇
  change (2^(C+σ.den).size).size ≤ 20+2*σ.den.size+4*n*(6+n.size+V.size)
  nlinarith only [hC,h₆,h₇,Nat.zero_le n]

theorem coordinate_bits {n m V : ℕ} (v : Fin n → Fin m → ℤ) (hv : ∀ i g, (v i g).natAbs ≤ V)
    (σ : ℚ) (i : Fin n) (g : Fin m) :
    bitSize (encodeRational (values v (denominator n V σ) i g)) ≤
      20+2*V.size+2*((m+1)^n*baseWidth n V σ) := by
  let Q := denominator n V σ
  let e := exponent i g
  have hQ : 1 ≤ Q := Nat.one_le_pow _ _ (by decide)
  have hi : Height (v i g : ℚ) (V+1) := by
    have h := hv i g
    simpa [Height] using (show (v i g).natAbs ≤ V+1 ∧ 1 ≤ V+1 by omega)
  have ho : Height (1:ℚ) 1 := by unfold Height; decide
  have hrec : Height (1/(Q:ℚ)) Q := by
    simpa using height_div _ _ _ _ ho (height_nat Q Q le_rfl hQ)
  have h := height_encoding _ _ (height_add _ _ _ _ hi (height_pow _ Q e hrec))
  have he : e ≤ (m+1)^n := by
    calc
      e ≤ (m+1)*(m+1)^i.val := Nat.mul_le_mul_right _ (by have := g.isLt; omega)
      _ = (m+1)^(i.val+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ (m+1)^n := Nat.pow_le_pow_right (by omega) i.isLt
  have hQw := denominator_size n V σ
  have hpow : (Q^e).size ≤ (m+1)^n*baseWidth n V σ+1 :=
    (size_pow_le Q e).trans (Nat.add_le_add_right (Nat.mul_le_mul he hQw) 1)
  have h₁ := size_mul_le 2 (V+1)
  have h₂ := size_mul_le (2*(V+1)) (Q^e)
  have h₃ := size_add_one_le V
  have hTwo : Nat.size 2 = 2 := by decide
  apply h.trans
  omega

end FairDivision.FE.MixedManna.KroneckerPerturbation
