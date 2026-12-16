module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div

/-! Evaluation of a power series modulo a power of a nonzero nonunit. -/
public section
noncomputable section
namespace SantaClaus.Tower
open Polynomial
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

abbrev Modulus (t : R) (L : ℕ) := Ideal.span ({t^L} : Set R)

def project (t : R) (L : ℕ) : R →+* R ⧸ Modulus t L := Ideal.Quotient.mk _

theorem project_eq_zero (t : R) (L : ℕ) (z : R) :
    project t L z = 0 ↔ t^L ∣ z := by
  unfold project Modulus
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private theorem polyProject (t : R) (L : ℕ) (p : K[X]) :
    project t L (aeval t (PowerSeries.trunc L (p : PowerSeries K))) =
      project t L (aeval t p) := by
  rw [← sub_eq_zero, ← map_sub, project_eq_zero, ← map_sub]
  have h : X ^ L ∣ PowerSeries.trunc L (p : PowerSeries K) - p := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hi, Polynomial.coeff_coe, sub_self]
  simpa only [map_pow, aeval_X] using map_dvd (aeval t) h

def jetMap (K : Type*) [Field K] (t : R) (L : ℕ) [Algebra K R] :
    PowerSeries K →+* R ⧸ Modulus t L where
  toFun f := project t L (aeval t (PowerSeries.trunc L f))
  map_zero' := by
    simp
  map_one' := by
    have h := polyProject t L (1 : K[X])
    rwa [Polynomial.coe_one, map_one (aeval t), map_one (project t L)] at h
  map_add' := by
    intro x y
    simp only [map_add]
  map_mul' := by
    intro x y
    rw [← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul, polyProject, map_mul,
      map_mul]

theorem jetMap_C (t : R) (L : ℕ) (x : K) :
    jetMap K t L (PowerSeries.C x) = project t L (algebraMap K R x) := by
  have h := polyProject t L (Polynomial.C x)
  rw [Polynomial.coe_C, aeval_C] at h
  exact h

theorem jetMap_X (K : Type*) [Field K] (t : R) (L : ℕ) [Algebra K R] :
    jetMap K t L PowerSeries.X = project t L t := by
  have h := polyProject t L (Polynomial.X : K[X])
  rw [Polynomial.coe_X, aeval_X] at h
  exact h

theorem jetMap_constantTerm (t : R) (L : ℕ) (f : PowerSeries K) :
    t ∣ aeval t (PowerSeries.trunc (L+1) f) -
      algebraMap K R (PowerSeries.constantCoeff f) := by
  have h := map_dvd (aeval t) (Polynomial.X_dvd_sub_C
    (p := PowerSeries.trunc (L+1) f))
  rwa [aeval_X, map_sub, aeval_C, PowerSeries.coeff_trunc,
    ite_eq_left (Nat.succ_pos _), PowerSeries.coeff_zero_eq_constantCoeff] at h

variable [IsDomain R]

private theorem dvdPolynomial {t : R} (ht : t ≠ 0) (hu : ¬IsUnit t) (L : ℕ) (p : K[X])
    (h : t^L ∣ aeval t p) : X^L ∣ p := by
  induction L generalizing p with
  | zero => simp
  | succ L ih =>
    have h0 : t ∣ aeval t p := (dvd_pow_self _ (Nat.succ_ne_zero L)).trans h
    have hc := map_dvd (aeval t) (Polynomial.X_dvd_sub_C (p := p))
    rw [aeval_X, map_sub, aeval_C] at hc
    have hx : X ∣ p := by
      apply Polynomial.X_dvd_iff.mpr
      by_contra he
      exact hu (isUnit_of_dvd_unit ((dvd_sub_right h0).mp hc)
        ((isUnit_iff_ne_zero.mpr he).map (algebraMap K R)))
    obtain ⟨q,rfl⟩ := hx
    rw [pow_succ',map_mul,aeval_X,mul_dvd_mul_iff_left ht] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih q h)

theorem jetMap_zero_iff {t : R} (ht : t ≠ 0) (hu : ¬IsUnit t) (L : ℕ)
    (f : PowerSeries K) : jetMap K t L f = 0 ↔ ∀ i : Fin L, PowerSeries.coeff i.val f = 0 := by
  change project t L (aeval t (PowerSeries.trunc L f)) = 0 ↔ _
  rw [project_eq_zero]
  constructor
  · intro h i
    have hh := Polynomial.X_pow_dvd_iff.mp (dvdPolynomial ht hu L _ h) i i.isLt
    rwa [PowerSeries.coeff_trunc, ite_eq_left i.isLt] at hh
  · intro h
    have he : PowerSeries.trunc L f = 0 := by
      ext i
      rw [PowerSeries.coeff_trunc, coeff_zero]
      split
      · exact h ⟨_, by assumption⟩
      · rfl
    rw [he,map_zero]
    exact dvd_zero _

end SantaClaus.Tower
