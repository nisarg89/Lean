import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonEquationMatrix
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Perm

/-! Integer coefficient bounds for univariate comparison determinants. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.ComparisonPolynomialHeight

def Bounded (p : Polynomial ℤ) (B : ℕ) := ∀ j, (p.coeff j).natAbs ≤ B

noncomputable def entry {n m : ℕ} (v : Fin n → Fin m → ℤ) (e : Fin n → Fin m → ℕ)
    (i : Fin n) (g : Fin m) : Polynomial ℤ := Polynomial.C (v i g) + Polynomial.X ^ e i g

theorem binomial {p : Polynomial ℤ} {B V : ℕ} (hp : Bounded p B) {c : ℤ} (hc : c.natAbs ≤ V) (e : ℕ) :
    Bounded (p*(Polynomial.C c+Polynomial.X^e)) (B*(V+1)) := by
  intro j
  rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul, Nat.mul_add, Nat.mul_one]
  apply Nat.add_le_add (Nat.mul_le_mul (hp j) hc)
  split <;> first | exact hp _ | simp

private theorem multiplication {n m V B : ℕ} (v : Fin n → Fin m → ℤ) (hv : ∀ i g, (v i g).natAbs ≤ V)
    (e : Fin n → Fin m → ℕ) (anchor : Fin n) (r : ComparisonEquationRow n m)
    (c : ComparisonEquationColumn n anchor) {p : Polynomial ℤ} (hp : Bounded p B) :
    Bounded (p*comparisonEquationMatrix (entry v e) anchor r c) (B*(V+1)) := by
  have hp' : Bounded p (B*(V+1)) := fun j => (hp j).trans (by rw [Nat.mul_succ]; omega)
  have hz : Bounded (0 : Polynomial ℤ) (B*(V+1)) := by simp [Bounded]
  have neg {f : Polynomial ℤ} (h : Bounded f (B*(V+1))) : Bounded (-f) (B*(V+1)) := by
    simpa [Bounded] using h
  have hh (i : Fin n) (g : Fin m) : Bounded (p * entry v e i g) (B*(V+1)) := binomial hp (hv i g) _
  have hne : r.2.1.1 ≠ r.2.1.2 := ne_of_lt r.2.2
  cases c with
  | inl a =>
    by_cases hi : a = r.2.1.1 <;> by_cases hj : a = r.2.1.2
    · exact (hne (hi.symm.trans hj)).elim
    · simpa [comparisonEquationMatrix,hi,hj,hne,Ne.symm hne] using hh r.2.1.1 r.1
    · simpa [comparisonEquationMatrix,hi,hj,hne,Ne.symm hne] using neg (hh r.2.1.2 r.1)
    · simpa [comparisonEquationMatrix,hi,hj,hne,Ne.symm hne] using hz
  | inr a =>
    by_cases hi : a.val = r.2.1.1 <;> by_cases hj : a.val = r.2.1.2
    · exact (hne (hi.symm.trans hj)).elim
    · simpa [comparisonEquationMatrix,hi,hj,hne,Ne.symm hne] using neg hp'
    · simpa [comparisonEquationMatrix,hi,hj,hne,Ne.symm hne] using hp'
    · simpa [comparisonEquationMatrix,hi,hj,hne,Ne.symm hne] using hz

theorem determinant {n m k V : ℕ} (v : Fin n → Fin m → ℤ) (hv : ∀ i g, (v i g).natAbs ≤ V)
    (e : Fin n → Fin m → ℕ) (anchor : Fin n) (rows : Fin k → ComparisonEquationRow n m)
    (cols : Fin k → ComparisonEquationColumn n anchor) :
    Bounded ((comparisonEquationMatrix (entry v e) anchor).submatrix rows cols).det
      (2*k.factorial*(V+1)^k) := by
  classical
  let A := (comparisonEquationMatrix (entry v e) anchor).submatrix rows cols
  let b := (V+1)^k
  have prodBound (π : Equiv.Perm (Fin k)) : Bounded (∏ i, A i (π i)) b := by
    have aux (S : Finset (Fin k)) : Bounded (∏ i ∈ S, A i (π i)) ((V+1)^S.card) := by
      induction S using Finset.induction_on with
      | empty => simp [Bounded,Polynomial.coeff_one]; intro j; split <;> decide
      | @insert i S hi ih =>
        rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,pow_succ,mul_comm (A i (π i))]
        exact multiplication v hv e anchor (rows i) (cols (π i)) ih
    simpa [b] using aux Finset.univ
  have sumBound (S : Finset (Equiv.Perm (Fin k))) :
      Bounded (∑ π ∈ S, ∏ i, A i (π i)) (S.card*b) := by
    induction S using Finset.induction_on with
    | empty => simp [Bounded]
    | @insert π S hi ih =>
      rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul]
      intro j
      rw [Polynomial.coeff_add]
      exact (Int.natAbs_add_le _ _).trans (by simpa [Nat.add_comm] using Nat.add_le_add (prodBound π j) (ih j))
  have dp (u : ℤˣ) : Bounded (A.detp u) (k.factorial*b) := by
    intro j
    apply (sumBound (Equiv.Perm.ofSign u) j).trans
    apply Nat.mul_le_mul_right
    simpa [Fintype.card_perm] using (Finset.card_le_univ (Equiv.Perm.ofSign u : Finset (Equiv.Perm (Fin k))))
  change Bounded A.det _
  rw [Matrix.det_eq_detp_sub_detp]
  intro j
  rw [sub_eq_add_neg,Polynomial.coeff_add,Polynomial.coeff_neg]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_neg]
  exact (Nat.add_le_add (dp 1 j) (dp (-1) j)).trans (by dsimp [b]; ring_nf <;> rfl)

end FairDivision.FE.MixedManna.ComparisonPolynomialHeight
