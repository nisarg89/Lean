import ArithmeticPrograms.WordPrograms.BoundedListSearch
import ArithmeticPrograms.Rational.CoordinateGridAvoidance
import Mathlib.Data.Finset.Sort

/-!
# Direct finite-family specialization scan

The proof of an available candidate may multiply the polynomials, but
the scan predicate tests the listed family one member at a time.
This avoids constructing an expanded product polynomial during the scan.
The current generic `Finset.toList` index enumeration is noncomputable; an
explicit list of selected minors is required for a final executable version.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A Boolean test that specializing the first coordinate at `a` leaves
every polynomial in a finite family nonzero. -/
noncomputable def familyFirstSpecializationNonzero
    {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → MvPolynomial (Fin (n + 1)) ℚ) (a : ℚ) : Bool :=
  I.toList.all fun j => decide
    (Polynomial.eval (MvPolynomial.C a)
      (MvPolynomial.finSuccEquiv ℚ n (P j)) ≠ 0)

/-- Scan rational candidates for the first value that keeps every family
member nonzero after first-coordinate specialization. -/
noncomputable def familyFirstSpecializationScan
    {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → MvPolynomial (Fin (n + 1)) ℚ)
    (S : Finset ℚ) : Nat × Option ℚ :=
  boundedFirst (familyFirstSpecializationNonzero I P) (S.sort (fun a b : ℚ => a ≤ b))

/-- The number of family-predicate invocations is at most the candidate
count. One invocation checks at most `I.card` polynomials. -/
theorem familyFirstSpecializationScan_tests_le_card
    {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → MvPolynomial (Fin (n + 1)) ℚ)
    (S : Finset ℚ) :
    (familyFirstSpecializationScan I P S).1 ≤ S.card := by
  calc
    (familyFirstSpecializationScan I P S).1 ≤ (S.sort (fun a b : ℚ => a ≤ b)).length :=
      boundedFirst_tests_le_length (familyFirstSpecializationNonzero I P) (S.sort (fun a b : ℚ => a ≤ b))
    _ = S.card := Finset.length_sort (fun a b : ℚ => a ≤ b)

theorem familyFirstSpecializationNonzero_eq_true_iff
    {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → MvPolynomial (Fin (n + 1)) ℚ) (a : ℚ) :
    familyFirstSpecializationNonzero I P a = true ↔
      ∀ j ∈ I,
        Polynomial.eval (MvPolynomial.C a)
          (MvPolynomial.finSuccEquiv ℚ n (P j)) ≠ 0 := by
  simp [familyFirstSpecializationNonzero, List.all_eq_true]

/-- The family predicate succeeds at some candidate whenever the grid
exceeds `d*|I|` and each member has first-coordinate degree at most `d`. -/
theorem exists_family_first_specialization
    {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → MvPolynomial (Fin (n + 1)) ℚ)
    (hP : ∀ j ∈ I, P j ≠ 0)
    (d : ℕ) (hdeg : ∀ j ∈ I, (P j).degreeOf 0 ≤ d)
    (S : Finset ℚ) (hsize : d * I.card < S.card) :
    ∃ a ∈ S, familyFirstSpecializationNonzero I P a = true := by
  classical
  let Q : MvPolynomial (Fin (n + 1)) ℚ := ∏ j ∈ I, P j
  have hQ : Q ≠ 0 := by
    dsimp [Q]
    exact Finset.prod_ne_zero_iff.mpr hP
  have hdegree : Q.degreeOf 0 < S.card := by
    have hbound : Q.degreeOf 0 ≤ d * I.card := by
      calc
        Q.degreeOf 0 ≤ ∑ j ∈ I, (P j).degreeOf 0 := by
          simpa only [Q] using MvPolynomial.degreeOf_prod_le 0 I P
        _ ≤ ∑ _j ∈ I, d := by
          apply Finset.sum_le_sum
          intro j hj
          exact hdeg j hj
        _ = d * I.card := by simp [Nat.mul_comm]
    exact hbound.trans_lt hsize
  obtain ⟨a, haS, haQ⟩ :=
    exists_nonzero_first_specialization Q hQ S hdegree
  have hprod :
      (∏ j ∈ I, Polynomial.eval (MvPolynomial.C a)
        (MvPolynomial.finSuccEquiv ℚ n (P j))) ≠ 0 := by
    simpa [Q, map_prod, Polynomial.eval_prod] using haQ
  refine ⟨a, haS, ?_⟩
  apply (familyFirstSpecializationNonzero_eq_true_iff I P a).2
  exact Finset.prod_ne_zero_iff.mp hprod

/-- The direct family scan returns a candidate preserving every nonzero
member and uses at most one family test per listed rational candidate. -/
theorem familyFirstSpecializationScan_success
    {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → MvPolynomial (Fin (n + 1)) ℚ)
    (hP : ∀ j ∈ I, P j ≠ 0)
    (d : ℕ) (hdeg : ∀ j ∈ I, (P j).degreeOf 0 ≤ d)
    (S : Finset ℚ) (hsize : d * I.card < S.card) :
    ∃ a : ℚ,
      (familyFirstSpecializationScan I P S).2 = some a ∧
      a ∈ S ∧
      (∀ j ∈ I,
        Polynomial.eval (MvPolynomial.C a)
          (MvPolynomial.finSuccEquiv ℚ n (P j)) ≠ 0) ∧
      (familyFirstSpecializationScan I P S).1 ≤ S.card := by
  obtain ⟨a, haS, haPred⟩ :=
    exists_family_first_specialization I P hP d hdeg S hsize
  have hex : ∃ b : ℚ, b ∈ (S.sort (fun a b : ℚ => a ≤ b)) ∧
      familyFirstSpecializationNonzero I P b = true := by
    exact ⟨a, by simpa only [Finset.mem_sort] using haS, haPred⟩
  obtain ⟨b, hbScan, hbMem, hbPred⟩ :=
    boundedFirst_success_of_exists
      (familyFirstSpecializationNonzero I P) (S.sort (fun a b : ℚ => a ≤ b)) hex
  refine ⟨b, hbScan, by simpa only [Finset.mem_sort] using hbMem, ?_,
    familyFirstSpecializationScan_tests_le_card I P S⟩
  exact (familyFirstSpecializationNonzero_eq_true_iff I P b).mp hbPred

end FairDivision.FE
