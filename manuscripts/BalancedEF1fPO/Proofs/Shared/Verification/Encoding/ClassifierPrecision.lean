import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPricePrecision

/-! The existing dyadic LP depth also accommodates any encoded polynomial active-row denominator cap. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.ClassifierPrecision
open Lax109476Proofs.RationalSizeBounds

def height (H D C : ℕ) := H+2*(D^2*C)

theorem height_size (H D C : ℕ) : (height H D C).size ≤ H.size+2*D.size+C.size+4 := by
  have h0 := size_add_le H (2*(D^2*C))
  have h1 := size_mul_le 2 (D^2*C)
  have h2 := size_mul_le (D^2) C
  have h3 := size_pow_le D 2
  have ht : Nat.size 2=2 := by decide
  dsimp [height]
  omega

theorem tolerance (n m H D C : ℕ) (hd : 1 ≤ D) (hc : 1 ≤ C) :
    2*spernerQPSelectedActiveResolutionEta n m (height H D C) ≤ spernerQPActiveResolutionEta D C := by
  let T := height H D C
  let X := D^2*C
  let Y := (spernerQPKKTSelectedFullCoordinateDenCap n m T)^2*(4*T^6)
  have x : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by dsimp [X]; positivity)
  have ht : 2*X ≤ T := by dsimp [X,T,height]; omega
  have hT : 1 ≤ T := by omega
  have hd' : 1 ≤ spernerQPKKTSelectedFullCoordinateDenCap n m T := by
    unfold spernerQPKKTSelectedFullCoordinateDenCap
    exact Nat.one_le_pow _ _ (by decide)
  have hY : 2*X ≤ Y := by
    have hpow : T ≤ T^6 := by simpa using Nat.pow_le_pow_right hT (show 1 ≤ 6 by decide)
    have hbig : 1 ≤ (spernerQPKKTSelectedFullCoordinateDenCap n m T)^2 := Nat.one_le_pow _ _ hd'
    dsimp only [Y]
    calc
      _ ≤ T := ht
      _ ≤ T^6 := hpow
      _ ≤ 1*(4*T^6) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hbig
  have hX : (0:ℚ)<X := by exact_mod_cast (show 0<X by omega)
  have hcmp : (2:ℚ)*X ≤ Y := by exact_mod_cast hY
  have hr := one_div_le_one_div_of_le (by positivity : (0:ℚ)<(2*(X:ℚ))^2)
    (pow_le_pow_left₀ (by positivity) hcmp 2)
  change 2*((1/(Y:ℚ)^2)/8) ≤ (1/(X:ℚ)^2)/8
  have eq : (1:ℚ)/(2*(X:ℚ))^2 = (1/(X:ℚ)^2)/4 := by ring
  rw [eq] at hr
  linarith only [hr,show (0:ℚ) ≤ 1/(X:ℚ)^2 by positivity]

end FairDivision.FE.MixedManna.Interval.ClassifierPrecision
