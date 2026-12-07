import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.StandardForm.IntegralPerturbation
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.KroneckerPerturbationBits

/-! Encoding lengths of the generic perturbation used by the integral interval search. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.IntegralPerturbation
open Lax759944.BinaryWordEncoding Lax109476.RationalEncoding Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds

theorem radius_den_size (n m V : ℕ) : (radius n m V).den.size ≤
    100*(n+2)*(n+m+V+32).size+1 := by
  let K := n+m+V+32
  have hK : 32 ≤ K := by dsimp [K]; omega
  have pos : 1 ≤ K := by omega
  let W (q : ℚ) (e : ℕ) := Height q (K^e)
  have nat (a : ℕ) (ha : a ≤ K) : W (a:ℚ) 1 := by
    simpa only [W,pow_one] using height_nat a K ha pos
  have add {q r : ℚ} {a b : ℕ} (hq : W q a) (hr : W r b) : W (q+r) (a+b+1) := by
    apply height_mono _ (height_add _ _ _ _ hq hr)
    simp only [pow_succ,pow_add]
    nlinarith only [Nat.mul_le_mul_left (K^a*K^b) (show 2 ≤ K by omega)]
  have mul {q r : ℚ} {a b : ℕ} (hq : W q a) (hr : W r b) : W (q*r) (a+b) := by
    simpa only [W,pow_add] using height_mul _ _ _ _ hq hr
  have div {q r : ℚ} {a b : ℕ} (hq : W q a) (hr : W r b) : W (q/r) (a+b) := by
    simpa only [W,pow_add] using height_div _ _ _ _ hq hr
  have mn {q r : ℚ} {a b : ℕ} (hq : W q a) (hr : W r b) : W (min q r) (a+b) := by
    rcases min_choice q r with h|h
    · rw [h]; exact height_mono _ hq (Nat.pow_le_pow_right pos (by omega))
    · rw [h]; exact height_mono _ hr (Nat.pow_le_pow_right pos (by omega))
  have hn := nat n (by dsimp [K]; omega)
  have hm := nat m (by dsimp [K]; omega)
  have hv := nat (V+1) (by dsimp [K]; omega)
  have one : W 1 1 := by dsimp [W]; simpa using height_mono 1 (by unfold Height; decide : Height 1 1) pos
  have two : W 2 1 := by simpa using nat 2 (by omega)
  have four : W 4 1 := by simpa using nat 4 (by omega)
  have eight : W 8 1 := by simpa using nat 8 (by omega)
  have twelve : W 12 1 := by simpa using nat 12 (by omega)
  have item : m*(V+1)+1 ≤ K^3 := by
    have hmul := Nat.mul_le_mul (show m ≤ K by dsimp [K]; omega) (show V+1 ≤ K by dsimp [K]; omega)
    nlinarith [Nat.mul_le_mul_left (K*K) (show 2 ≤ K by omega)]
  have hD : W (paretoDen n m (V+1):ℚ) (4*(n+1)) := by
    apply height_nat _ _ _ (Nat.one_le_pow _ _ pos)
    unfold paretoDen
    calc
      _ ≤ K^(n+1)*(K^3)^(n+1) := Nat.mul_le_mul
        ((Nat.factorial_le_pow (n+1)).trans (Nat.pow_le_pow_left (by dsimp [K]; omega) _))
        (Nat.pow_le_pow_left item _)
      _ = _ := by rw [←pow_mul,←pow_add]; congr 1; omega
  have q := div one four
  have floor := div q (mul (mul four hn) (add q (mul hn (mul (mul two hm) hv))))
  have delta := mn one (mn (div q (mul (mul four hn) (add hn two))) (mn (div floor twelve) (div floor hD)))
  have hr := div delta (mul eight (add hm one))
  have e : (radius n m V).den ≤ K^(100*(n+2)) := by
    have hc := hr.2.trans (Nat.pow_le_pow_right pos (show _ ≤ 100*(n+2) by omega))
    simpa only [radius,deltaRat,floorRat,Nat.cast_add,Nat.cast_one] using hc
  exact (Nat.size_le_size e).trans (size_pow_le K _)

theorem coordinate_bits {n m V : ℕ} (v : Fin n → Fin m → ℤ) (hv : ∀ i g,(v i g).natAbs ≤ V)
    (i : Fin n) (g : Fin m) :
    bitSize (encodeRational (values v V i g)) ≤
      20+2*V.size+2*((m+1)^n*(22+200*(n+2)*(n+m+V+32).size+4*n*(6+n.size+V.size))) := by
  have h := KroneckerPerturbation.coordinate_bits v hv (radius n m V) i g
  have hb : KroneckerPerturbation.baseWidth n V (radius n m V) ≤
      22+200*(n+2)*(n+m+V+32).size+4*n*(6+n.size+V.size) := by
    unfold KroneckerPerturbation.baseWidth
    nlinarith only [radius_den_size n m V]
  apply h.trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hb)) _

end FairDivision.FE.MixedManna.Interval.IntegralPerturbation
