module

public import Algorithms.SC.Truncated
public import Algorithms.SC.TowerKernel
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Algebra

/-! Truncated evaluation at a regular point of an additive extension. -/
public section
noncomputable section
namespace SantaClaus.Tower
open TauCeti TauCeti.AlgebraicGeometry

@[expose] def liftRoot {R : Type*} [CommRing R] (a rhs : R) (k : ℕ) :=
  (fun p : R => rhs - p ^ 128)^[k] a

theorem liftRoot_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a rhs : R) (k : ℕ) :
    f (liftRoot a rhs k) = liftRoot (f a) (f rhs) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold liftRoot at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [map_sub, map_pow, ih]

theorem liftRoot_error {R : Type*} [CommRing R] [CharP R 2] (a y : R) (k : ℕ) :
    y - liftRoot a (y^128+y) k = (y-a)^(128^k) := by
  induction k with
  | zero => simp [liftRoot]
  | succ k ih =>
    unfold liftRoot at *
    rw [Function.iterate_succ_apply', pow_succ (128:ℕ), pow_mul, ← ih]
    generalize (fun p : R => y ^ 128 + y - p ^ 128)^[k] a = z
    have he : (y - z) ^ 128 = y ^ 128 - z ^ 128 :=
      sub_pow_char_pow y z 7 (p := 2)
    change y - (y ^ 128 + y - z ^ 128) = (y - z) ^ 128
    rw [show y - (y ^ 128 + y - z ^ 128) = -(y ^ 128 - z ^ 128) by ring,
      CharTwo.neg_eq, he]

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {Q : Place K F}

theorem dvd_iff_ord {x y : Q.integers} (hx : (x : F) ≠ 0) (hy : (y : F) ≠ 0) :
    x ∣ y ↔ Q.ord x ≤ Q.ord y := by
  constructor
  · rintro ⟨u,rfl⟩
    have hn : (u : F) ≠ 0 := right_ne_zero_of_mul hy
    change Q.ord (x : F) ≤ Q.ord ((x : F) * u)
    rw [Q.ord_mul hx hn]
    exact le_add_of_nonneg_right (Q.mem_integers_iff_ord_nonneg.mp u.property)
  · intro h
    have hm : (y : F) / x ∈ Q.integers := by
      rw [Q.mem_integers_iff_ord_nonneg,Q.ord_div hy hx]
      exact sub_nonneg.mpr h
    exact ⟨⟨(y : F) / x, hm⟩, Subtype.ext (mul_div_cancel₀ (y : F) hx).symm⟩

theorem liftRoot_project [CharP K 2] (hq : Q.degree = 1)
    {L d : ℕ} {t y : Q.integers} (ht : (t : F) ≠ 0) (hd : Q.ord t ≤ d)
    {a : K} (ha : Q.evalAtRational hq y = a)
    {rhs : PowerSeries K} (he : jetMap K t L rhs = project t L (y^128+y)) :
    jetMap K t L (liftRoot (PowerSeries.C a) rhs (L*d)) = project t L y := by
  let _ : CharP Q.integers 2 := charP_of_injective_ringHom (algebraMap K Q.integers).injective 2
  rw [liftRoot_map, he, jetMap_C, ← liftRoot_map, eq_comm, ← sub_eq_zero, ← map_sub,
    liftRoot_error, project_eq_zero]
  let z := y - algebraMap K Q.integers a
  by_cases hz : (z : F) = 0
  · have he : z = 0 := Subtype.ext hz
    change t ^ L ∣ z ^ (128 ^ (L*d))
    rw [he, zero_pow (by positivity : 128 ^ (L*d) ≠ 0)]
    exact dvd_zero _
  have hz' : 1 ≤ Q.ord (z : F) := by
    have he : (z : F) = (y : F) - algebraMap K F (Q.evalAtRational hq y) := by
      rw [ha, ← Q.coe_algebraMap_constants]
      rfl
    rw [he] at hz ⊢
    exact Place.one_le_ord_sub_evalAtRational hq hz
  apply (dvd_iff_ord (x := t^L) (y := z ^ (128 ^ (L*d))) (pow_ne_zero L ht)
    (pow_ne_zero _ hz)).mpr
  change Q.ord ((t : F) ^ L) ≤ Q.ord ((z : F) ^ (128 ^ (L*d)))
  rw [Q.ord_pow, Q.ord_pow]
  apply (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg L)).trans
  apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg _) hz')
  exact_mod_cast (Nat.lt_pow_self (n := L*d) (by decide : 1 < 128)).le

theorem jetDetect (hF : IsFunctionField K F) {P : Place K F} (hp : P.degree = 1)
    (hne : Q ≠ P) {m L : ℕ} (hm : m < L) {t z : Q.integers} (ht : (t : F) ≠ 0)
    (ho : 1 ≤ Q.ord t) {p : PowerSeries K} (hz : (z : F) ∈ riemannRochSpace
      ((m : ℤ) • WeilDivisor.ofPoint P)) (he : jetMap K t L p = project t L z) :
    (z : F) = 0 ↔ ∀ i : Fin L, PowerSeries.coeff i.val p = 0 := by
  have ht' : t ≠ 0 := fun hh => ht (by rw [hh]; rfl)
  have hu : ¬IsUnit t := by rw [Q.isUnit_iff_ord_eq_zero ht]; omega
  rw [← jetMap_zero_iff ht' hu, he, project_eq_zero]
  constructor
  · intro h
    have hz0 : z = 0 := Subtype.ext h
    rw [hz0]; exact dvd_zero _
  intro h
  by_contra hne'
  have hl := (dvd_iff_ord (x := t^L) (by change (t : F)^L ≠ 0; exact pow_ne_zero _ ht)
    hne').mp h
  change Q.ord ((t : F)^L) ≤ Q.ord z at hl
  rw [Q.ord_pow] at hl
  have hu' := ord_le_of_section hF hp hne hne' hz
  have hm' : (m : ℤ) < L := by exact_mod_cast hm
  exact hm'.not_ge ((le_mul_of_one_le_right (Nat.cast_nonneg L) ho).trans (hl.trans hu'))

end SantaClaus.Tower
