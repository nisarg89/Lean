import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Roots

/-!
# Greedy avoidance of finitely many polynomial zero sets

The fixed-agent perturbation algorithm must avoid determinant zeros without
enumerating a full Cartesian grid. The first step treats a polynomial in
`n + 1` variables as a univariate polynomial over the ring of polynomials
in the remaining variables. A grid with more points than its degree contains
a coordinate value whose specialization is still a nonzero polynomial.

This is the one-coordinate root bound used inside Mathlib's proof of
Schwartz–Zippel. It has a deterministic search interpretation: test the
grid points in order and retain the first nonzero specialization.
-/

set_option autoImplicit false

namespace FairDivision.FE

open MvPolynomial

/-- A finite grid with more points than the degree in the first coordinate
contains a specialization that leaves a nonzero polynomial in the remaining
coordinates. This is the local step in the coordinatewise grid search. -/
theorem exists_nonzero_first_specialization
    {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℚ)
    (hP : P ≠ 0) (S : Finset ℚ)
    (hcard : P.degreeOf 0 < S.card) :
    ∃ a ∈ S,
      Polynomial.eval (MvPolynomial.C a)
        (MvPolynomial.finSuccEquiv ℚ n P) ≠ 0 := by
  classical
  let q : Polynomial (MvPolynomial (Fin n) ℚ) :=
    MvPolynomial.finSuccEquiv ℚ n P
  have hq : q ≠ 0 := by
    intro h
    apply hP
    exact (MvPolynomial.finSuccEquiv ℚ n).injective
      (by simpa [q] using h)
  by_contra hnone
  push_neg at hnone
  have hall : ∀ a : S, q.eval (MvPolynomial.C (a : ℚ)) = 0 := by
    intro a
    exact hnone a a.property
  have hf : Function.Injective
      (fun a : S => (MvPolynomial.C (a : ℚ) : MvPolynomial (Fin n) ℚ)) := by
    intro a b hab
    exact Subtype.ext ((MvPolynomial.C_injective (Fin n) ℚ) hab)
  have hdegree : q.natDegree < Fintype.card S := by
    simpa only [q, MvPolynomial.natDegree_finSuccEquiv,
      Fintype.card_coe] using hcard
  exact hq (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hf hall hdegree)

/-- Choosing a coordinate value cannot increase the degree of any remaining
coordinate. This invariant permits the same grid-size bound at every stage. -/
theorem degreeOf_first_specialization_le
    {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℚ)
    (a : ℚ) (j : Fin n) :
    (Polynomial.eval (MvPolynomial.C a)
      (MvPolynomial.finSuccEquiv ℚ n P)).degreeOf j ≤
      P.degreeOf j.succ := by
  classical
  let q := MvPolynomial.finSuccEquiv ℚ n P
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine (MvPolynomial.degreeOf_sum_le j q.support
    (fun k => q.coeff k * (MvPolynomial.C a) ^ k)).trans ?_
  apply Finset.sup_le
  intro k hk
  calc
    (q.coeff k * (MvPolynomial.C a) ^ k).degreeOf j
        ≤ (q.coeff k).degreeOf j := by
          simpa only [← map_pow] using
            (MvPolynomial.degreeOf_mul_C_le (q.coeff k) j (a ^ k))
    _ ≤ P.degreeOf j.succ := by
          simpa only [q] using
            (MvPolynomial.degreeOf_coeff_finSuccEquiv P j k)

/-- A nonzero polynomial has a nonzero evaluation on a product grid whenever
each coordinate grid exceeds its degree in that coordinate. The proof
specializes one coordinate at a time. It therefore needs at most the sum
of grid sizes in polynomial identity tests, rather than the product.
Effective coefficient representation and bit costs remain separate. -/
theorem exists_nonzero_eval_coordinate_grid :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℚ)
      (hP : P ≠ 0) (S : Fin n → Finset ℚ)
      (hcard : ∀ i, P.degreeOf i < (S i).card),
      ∃ z : Fin n → ℚ,
        (∀ i, z i ∈ S i) ∧ MvPolynomial.eval z P ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro P hP S hcard
    refine ⟨Fin.elim0, ?_, ?_⟩
    · intro i
      exact i.elim0
    · rw [P.eq_C_of_isEmpty] at hP ⊢
      simpa using hP
  | succ n ih =>
    intro P hP S hcard
    obtain ⟨a, haS, ha⟩ :=
      exists_nonzero_first_specialization P hP (S 0) (hcard 0)
    let Q : MvPolynomial (Fin n) ℚ :=
      Polynomial.eval (MvPolynomial.C a)
        (MvPolynomial.finSuccEquiv ℚ n P)
    have hQ : Q ≠ 0 := ha
    have hQcard : ∀ j : Fin n, Q.degreeOf j < (S j.succ).card := by
      intro j
      exact (degreeOf_first_specialization_le P a j).trans_lt (hcard j.succ)
    obtain ⟨z, hz, hval⟩ := ih Q hQ (fun j => S j.succ) hQcard
    refine ⟨Fin.cases a z, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact haS
      · intro j
        exact hz j
    · have hident : MvPolynomial.eval z Q =
          MvPolynomial.eval (Fin.cases a z) P := by
        simpa only [Q, MvPolynomial.eval_C] using
          (MvPolynomial.eval_polynomial_eval_finSuccEquiv
            (x := z) P (MvPolynomial.C a))
      exact hident ▸ hval

/-- Coordinatewise grid avoidance for a finite family. Multiplying the
polynomials is a proof device: it certifies simultaneous preservation of all
nonzero determinant minors. If each has coordinate degree at most `d`, a
uniform grid of `d * |I| + 1` points suffices. -/
theorem exists_simultaneous_nonzero_eval_coordinate_grid
    {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → MvPolynomial (Fin n) ℚ)
    (hP : ∀ j ∈ I, P j ≠ 0)
    (d : ℕ) (hdeg : ∀ j ∈ I, ∀ k, (P j).degreeOf k ≤ d)
    (S : Fin n → Finset ℚ)
    (hsize : ∀ k, d * I.card < (S k).card) :
    ∃ z : Fin n → ℚ,
      (∀ k, z k ∈ S k) ∧
      ∀ j ∈ I, MvPolynomial.eval z (P j) ≠ 0 := by
  classical
  let Q : MvPolynomial (Fin n) ℚ := ∏ j ∈ I, P j
  have hQ : Q ≠ 0 := by
    dsimp [Q]
    exact Finset.prod_ne_zero_iff.mpr hP
  have hQcard : ∀ k, Q.degreeOf k < (S k).card := by
    intro k
    have hbound : Q.degreeOf k ≤ d * I.card := by
      calc
        Q.degreeOf k ≤ ∑ j ∈ I, (P j).degreeOf k := by
          simpa only [Q] using MvPolynomial.degreeOf_prod_le k I P
        _ ≤ ∑ _j ∈ I, d := by
          apply Finset.sum_le_sum
          intro j hj
          exact hdeg j hj k
        _ = d * I.card := by simp [Nat.mul_comm]
    exact hbound.trans_lt (hsize k)
  obtain ⟨z, hz, hQz⟩ :=
    exists_nonzero_eval_coordinate_grid Q hQ S hQcard
  refine ⟨z, hz, ?_⟩
  have hprod : (∏ j ∈ I, MvPolynomial.eval z (P j)) ≠ 0 := by
    simpa only [Q, MvPolynomial.eval_prod] using hQz
  exact Finset.prod_ne_zero_iff.mp hprod

/-- The rational image of the integer choices `1,…,Q`. -/
def positiveIntegerGrid (Q : ℕ) : Finset ℚ :=
  (Finset.range Q).image (fun k : ℕ => ((k + 1 : ℕ) : ℚ))

theorem card_positiveIntegerGrid (Q : ℕ) :
    (positiveIntegerGrid Q).card = Q := by
  classical
  have hinj : Function.Injective (fun k : ℕ => ((k + 1 : ℕ) : ℚ)) := by
    intro a b h
    have hnat : a + 1 = b + 1 := Nat.cast_injective h
    exact Nat.add_right_cancel hnat
  unfold positiveIntegerGrid
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- The concrete integer grid needed for the fixed-agent determinant
perturbation. Its length is `d * |I| + 1`, where `d` bounds each minor's
degree in each valuation coordinate. -/
theorem exists_simultaneous_nonzero_on_integer_grid
    {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → MvPolynomial (Fin n) ℚ)
    (hP : ∀ j ∈ I, P j ≠ 0)
    (d : ℕ) (hdeg : ∀ j ∈ I, ∀ k, (P j).degreeOf k ≤ d) :
    ∃ z : Fin n → ℚ,
      (∀ k, z k ∈ positiveIntegerGrid (d * I.card + 1)) ∧
      ∀ j ∈ I, MvPolynomial.eval z (P j) ≠ 0 := by
  apply exists_simultaneous_nonzero_eval_coordinate_grid
    I P hP d hdeg (fun _ => positiveIntegerGrid (d * I.card + 1))
  intro k
  rw [card_positiveIntegerGrid]
  exact Nat.lt_succ_self _

/-- Every grid value is a rational integer from `1` through `Q`. -/
theorem positiveIntegerGrid_bounds
    {Q : ℕ} {x : ℚ} (hx : x ∈ positiveIntegerGrid Q) :
    1 ≤ x ∧ x ≤ (Q : ℚ) := by
  classical
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  have hkQ : k < Q := Finset.mem_range.mp hk
  constructor
  · exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  · exact_mod_cast Nat.succ_le_of_lt hkQ

/-- The integer-grid affine substitution moves a rational value by at most
`η`, with no division by zero because the grid length is positive. -/
theorem abs_integer_grid_perturbation_le
    {Q : ℕ} (hQ : 0 < Q) (v η x : ℚ) (hη : 0 ≤ η)
    (hx : x ∈ positiveIntegerGrid Q) :
    |v + η * x / Q - v| ≤ η := by
  obtain ⟨hxone, hxQ⟩ := positiveIntegerGrid_bounds hx
  have hQrat : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hxzero : (0 : ℚ) ≤ x := le_trans (by norm_num) hxone
  have hshift : 0 ≤ η * x / Q :=
    div_nonneg (mul_nonneg hη hxzero) hQrat.le
  have hupper : η * x / Q ≤ η := by
    apply (div_le_iff₀ hQrat).mpr
    exact mul_le_mul_of_nonneg_left hxQ hη
  calc
    |v + η * x / Q - v| = |η * x / Q| := by ring_nf
    _ = η * x / Q := abs_of_nonneg hshift
    _ ≤ η := hupper

end FairDivision.FE
