import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! A determinant has a bounded weighted degree when its column bounds add up. -/

set_option autoImplicit false
open scoped Pointwise

namespace FairDivision.Optimization.WeightedDeterminantDegree
open MvPolynomial

def Bounded {σ R : Type*} [CommRing R] (W : (σ →₀ ℕ) →+ ℕ) (d : ℕ) (p : MvPolynomial σ R) :=
  ∀ e ∈ p.support, W e ≤ d

theorem constant {σ R : Type*} [CommRing R] (W : (σ →₀ ℕ) →+ ℕ) (d : ℕ) (v : R) :
    Bounded W d (C v) := by
  classical
  intro e he
  have h := MvPolynomial.support_monomial_subset (s := (0 : σ →₀ ℕ)) (a := v) he
  obtain rfl := Finset.mem_singleton.mp h
  simp

theorem «variable» {σ R : Type*} [CommRing R] [Nontrivial R] (W : (σ →₀ ℕ) →+ ℕ) (s : σ) :
    Bounded W (W (Finsupp.single s 1)) (X s : MvPolynomial σ R) := by
  classical
  intro e he
  rw [MvPolynomial.support_X, Finset.mem_singleton] at he
  exact he ▸ le_rfl

theorem add {σ R : Type*} [CommRing R] {W : (σ →₀ ℕ) →+ ℕ} {d : ℕ} {p q : MvPolynomial σ R}
    (hp : Bounded W d p) (hq : Bounded W d q) : Bounded W d (p+q) := by
  classical
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with a | b
  · exact hp _ a
  · exact hq _ b

theorem sub {σ R : Type*} [CommRing R] {W : (σ →₀ ℕ) →+ ℕ} {d : ℕ} {p q : MvPolynomial σ R}
    (hp : Bounded W d p) (hq : Bounded W d q) : Bounded W d (p-q) := by
  classical
  rw [sub_eq_add_neg]
  apply add hp
  intro e he
  apply hq
  simpa [MvPolynomial.mem_support_iff] using he

theorem determinant {σ R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (W : (σ →₀ ℕ) →+ ℕ) (A : Matrix ι ι (MvPolynomial σ R)) (d : ι → ℕ)
    (h : ∀ i j, Bounded W (d j) (A i j)) : Bounded W (∑ j, d j) A.det := by
  classical
  have hp (π : Equiv.Perm ι) : Bounded W (∑ j, d j) (∏ i, A i (π i)) := by
    rw [← Equiv.sum_comp π d]
    have aux (S : Finset ι) : Bounded W (∑ i ∈ S, d (π i)) (∏ i ∈ S, A i (π i)) := by
      induction S using Finset.induction_on with
      | empty => simpa using constant W 0 (1:R)
      | @insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi]
        intro z hz
        obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hz)
        rw [map_add]
        exact Nat.add_le_add (h _ _ _ hu) (ih _ hv)
    exact aux Finset.univ
  have hd (sgn : ℤˣ) : Bounded W (∑ j, d j) (A.detp sgn) := by
    intro z hz
    obtain ⟨π,_,hπ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hz)
    exact hp π z hπ
  rw [Matrix.det_eq_detp_sub_detp]
  exact sub (hd 1) (hd (-1))

end FairDivision.Optimization.WeightedDeterminantDegree
