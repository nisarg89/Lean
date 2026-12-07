import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.ComputableMesh
import Lax109476Proofs.RationalArithmeticBounds

/-! Rational parameter choices for finite exactness of the interval search. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval
open Optimization Lax109476Proofs.RationalArithmeticBounds

def paretoDen (n m V : ℕ) := Nat.factorial (n+1)*(m*V+1)^(n+1)

def floorRat (n m V : ℕ) : ℚ := (1/4) / (4*n*((1/4)+n*(2*m*V)))

def deltaRat (n m V : ℕ) : ℚ :=
  min 1 (min ((1/4)/(4*n*(n+2))) (min (floorRat n m V/12) (floorRat n m V/paretoDen n m V)))

def lambdaRat (n m V : ℕ) : ℚ := deltaRat n m V / (4*(1+(n+m)*(4*(V:ℚ)+1)^2))

def etaRat (n m H V : ℕ) : ℚ := deltaRat n m V/(4*(1+2*n*H^2*(4*(V:ℚ)+1)))

def kappaRat (n m H V : ℕ) : ℚ := etaRat n m H V * deltaRat n m V / 4

def chiRat (n m V : ℕ) : ℚ := deltaRat n m V/n

def exactMesh (n m H V : ℕ) := (labelSlopes n m H V (lambdaRat n m V) (etaRat n m H V) (1/4)).mesh
  (lambdaRat n m V) (kappaRat n m H V) (chiRat n m V)

theorem exact_precision {n : ℕ} (hn : 0<n) (m V : ℕ) :
    let rho := supportFloor n m V (1/4)
    let delta : ℝ := deltaRat n m V
    0 < delta ∧ delta ≤ min 1 ((1/4)/(4*(n:ℝ)*(n+2))) ∧
      (1/4)+3*delta/rho < 1 ∧ delta/4 < rho/((paretoDen n m V:ℕ):ℝ) := by
  let r := floorRat n m V
  let D := paretoDen n m V
  let e := deltaRat n m V
  have hnq : (0:ℚ)<n := by exact_mod_cast hn
  have hr : 0 < r := by dsimp [r,floorRat]; positivity
  have hD : 0 < D := by dsimp [D,paretoDen]; positivity
  have hDq : (0:ℚ) < D := by exact_mod_cast hD
  have he : 0 < e := by dsimp [e,deltaRat]; exact lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have he1 : e ≤ 1 := min_le_left _ _
  have hen : e ≤ (1/4)/(4*(n:ℚ)*(n+2)) := (min_le_right _ _).trans (min_le_left _ _)
  have hef : e ≤ r/12 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hep : e ≤ r/D := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have fair : (1/4:ℚ)+3*e/r < 1 := by
    have h : 3*e/r ≤ 1/4 := (div_le_iff₀ hr).mpr (by linarith only [hef])
    linarith
  have pareto : e/4 < r/D := by linarith only [he,hep]
  have hcast : (r:ℝ)= supportFloor n m V (1/4) := by simp [r,floorRat,supportFloor]
  dsimp only
  rw [← hcast]
  have castle {a b : ℚ} (h : a ≤ b) : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast h
  have castlt {a b : ℚ} (h : a < b) : (a:ℝ) < (b:ℝ) := by exact_mod_cast h
  have h₁ := castle hen
  have h₂ := castlt fair
  push_cast at h₁ h₂
  exact ⟨by exact_mod_cast he,le_min (by exact_mod_cast he1) h₁,h₂,by exact_mod_cast pareto⟩

/-- Individual sizes are binary, including the determinant bound which can be exponentially large.
The exponent on the final table size is universal. -/
theorem exact_mesh_size (n m H V : ℕ) :
    (exactMesh n m H V).size ≤ 100000000*(n+2)*(n.size+m.size+H.size+V.size+10) := by
  let W := fun (q : ℚ) (k : ℕ) => Height q (2^k)
  have N (u : ℕ) : W (u:ℚ) (u.size+1) := by
    have hnum : u ≤ 2^(u.size+1) := Nat.le_of_lt ((Nat.lt_size_self u).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have one : 1 ≤ 2^(u.size+1) := Nat.one_le_two_pow
    simpa only [W,Height,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast] using And.intro hnum one
  have add {q r : ℚ} {b c : ℕ} (hq : W q b) (hr : W r c) : W (q+r) (b+c+1) := by
    simpa only [W,pow_add,pow_one,mul_assoc,mul_left_comm,mul_comm] using height_add _ _ _ _ hq hr
  have mul {q r : ℚ} {b c : ℕ} (hq : W q b) (hr : W r c) : W (q*r) (b+c) := by
    simpa only [W,pow_add] using height_mul _ _ _ _ hq hr
  have div {q r : ℚ} {b c : ℕ} (hq : W q b) (hr : W r c) : W (q/r) (b+c) := by
    simpa only [W,pow_add] using height_div _ _ _ _ hq hr
  have pow {q : ℚ} {b : ℕ} (k : ℕ) (hq : W q b) : W (q^k) (k*b) := by
    induction k with
    | zero => simp only [zero_mul,pow_zero]; unfold W Height; decide
    | succ k ih => simpa only [pow_succ,Nat.succ_mul] using mul ih hq
  have mn {q r : ℚ} {b c : ℕ} (hq : W q b) (hr : W r c) : W (min q r) (b+c) := by
    rcases le_total q r with h | h
    · rw [min_eq_left h]; exact height_mono _ hq (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [min_eq_right h]; exact height_mono _ hr (Nat.pow_le_pow_right (by decide) (by omega))
  have width {q : ℚ} {k : ℕ} (hq : W q k) : q.den.size ≤ 2*k+1 :=
    (Nat.size_le_size hq.2).trans (by simpa only [show (Nat.size 2)=2 by decide,Nat.mul_comm] using Lax109476Proofs.RationalSizeBounds.size_pow_le 2 k)
  have dsize : (paretoDen n m V).size ≤ (n+2)*(3+n.size+m.size+V.size) := by
    have bound := Lax109476Proofs.RationalSizeBounds.size_mul_le (n+1).factorial ((m*V+1)^(n+1))
    have f := Lax109476Proofs.RationalSizeBounds.size_factorial_le (n+1)
    have p := Lax109476Proofs.RationalSizeBounds.size_pow_le (m*V+1) (n+1)
    have e := Lax109476Proofs.RationalSizeBounds.size_add_one_le n
    have b := Lax109476Proofs.RationalSizeBounds.size_add_one_le (m*V)
    have g := Lax109476Proofs.RationalSizeBounds.size_mul_le m V
    unfold paretoDen
    have f' := Nat.mul_le_mul_left (n+1) e
    have b' := Nat.mul_le_mul_left (n+1) (b.trans (Nat.add_le_add_right g 1))
    nlinarith only [bound,f,p,e,b,g,f',b',Nat.zero_le (n*m.size),Nat.zero_le (n*V.size),Nat.zero_le n.size,Nat.zero_le m.size,Nat.zero_le V.size]
  let rad := (labelSlopes n m H V (lambdaRat n m V) (etaRat n m H V) (1/4)).radius
    (lambdaRat n m V) (kappaRat n m H V) (chiRat n m V)
  change rad.den.size ≤ _

  have one : W 1 1 := by unfold W Height; decide
  have two : W 2 2 := by unfold W Height; decide
  have four : W 4 3 := by unfold W Height; decide
  have twelve : W 12 4 := by unfold W Height; decide
  have q := div one four
  have hn := N n
  have hm := N m
  have hH := N H
  have hV := N V
  have hD := N (paretoDen n m V)
  have r := div q (mul (mul four hn) (add q (mul hn (mul (mul two hm) hV))))
  have d := mn one (mn (div q (mul (mul four hn) (add hn two))) (mn (div r twelve) (div r hD)))
  have K := add (mul four hV) one
  have lam := div d (mul four (add one (mul (add hn hm) (pow 2 K))))
  have eta := div d (mul four (add one (mul (mul (mul two hn) (pow 2 hH)) K)))
  have kap := div (mul eta d) four
  have chi := div d hn
  have R := mul (mul two K) (mul (mul hn hm) hV)
  have L := add (add hm (mul hn hH)) (mul (mul (mul two lam) K) (add hn hm))
  have U := mul hm hV
  have bonus := mul eta (mul (mul two hn) (pow 2 hH))
  have G := mul (mul two hn) (add (mul (mul two hm) hV) (mul two q))
  have e := div kap (mul four (add one bonus))
  have radWidth := mn (div e (mul two (add one R)))
    (mn (div (mul lam (pow 2 (div e two))) (mul (mul four (add one L)) (add one R)))
      (mn (div kap (mul four (add one U))) (div chi (mul two (add one G)))))
  dsimp [rad,LabelSlopes.radius,LabelSlopes.priceError,labelSlopes,kappaRat,chiRat,lambdaRat,etaRat,deltaRat,floorRat]
  push_cast
  exact (width radWidth).trans (by
    nlinarith only [dsize,Nat.zero_le n,Nat.zero_le n.size,Nat.zero_le H.size,Nat.zero_le m.size,Nat.zero_le V.size,
      Nat.zero_le (n*n.size),Nat.zero_le (n*m.size),Nat.zero_le (n*H.size),Nat.zero_le (n*V.size)])

end FairDivision.FE.MixedManna.Interval
