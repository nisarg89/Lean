import FairDivision.Computation.Optimization.Convexity.RowKroneckerCode
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-! Substitution by row-coded powers is faithful on all row-sparse polynomial supports. -/

set_option autoImplicit false

namespace FairDivision.Optimization.RowKroneckerPolynomial
open RowKroneckerCode

noncomputable def substitute (n m : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n × Fin m) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun s => Polynomial.X ^ exponent s.1 s.2)

def weight {n m : ℕ} (e : (Fin n × Fin m) →₀ ℕ) : ℕ := code fun i g => e (i,g)

theorem monomial {n m : ℕ} {R : Type*} [CommRing R] (e : (Fin n × Fin m) →₀ ℕ) (c : R) :
    substitute n m R (MvPolynomial.monomial e c) = Polynomial.monomial (weight e) c := by
  classical
  rw [substitute, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.C_mul_X_pow_eq_monomial]
  congr 2
  rw [Fintype.sum_prod_type]
  simp [weight,code,Nat.mul_comm]

theorem coefficient {n m : ℕ} {R : Type*} [CommRing R] (hm : 0 < m)
    (p : MvPolynomial (Fin n × Fin m) R)
    (hp : ∀ e ∈ p.support, ∀ i, ∑ g : Fin m, e (i,g) ≤ 1)
    (e : (Fin n × Fin m) →₀ ℕ) (he : e ∈ p.support) :
    (substitute n m R p).coeff (weight e) = p.coeff e := by
  classical
  have expand : substitute n m R p = ∑ e ∈ p.support, Polynomial.monomial (weight e) (p.coeff e) := by
    conv_lhs => rw [p.as_sum,map_sum]
    simp only [monomial]
  rw [expand,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem e he]
  · simp
  · intro d hd hne
    have hdiff : weight d ≠ weight e := by
      intro h
      have hh := code_injective hm (hp d hd) (hp e he) h
      apply hne
      ext z
      exact congrFun (congrFun hh z.1) z.2
    simp [Polynomial.coeff_monomial,hdiff,Ne.symm hdiff]

theorem nonzero {n m : ℕ} {R : Type*} [CommRing R] (hm : 0 < m)
    (p : MvPolynomial (Fin n × Fin m) R)
    (hp : ∀ e ∈ p.support, ∀ i, ∑ g : Fin m, e (i,g) ≤ 1) (hn : p ≠ 0) :
    substitute n m R p ≠ 0 := by
  classical
  have hex : p.support.Nonempty := by
    by_contra! h
    exact hn (by rw [p.as_sum,h]; simp)
  obtain ⟨e,he⟩ := hex
  intro hz
  have keep := coefficient hm p hp e he
  rw [hz,Polynomial.coeff_zero] at keep
  exact (MvPolynomial.mem_support_iff.mp he) keep.symm

end FairDivision.Optimization.RowKroneckerPolynomial
