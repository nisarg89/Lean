import ArithmeticPrograms.Rational.FamilyGridSearch

/-!
# Computable minor-list specialization scan

Unlike a generic `Finset.toList`, the input family is an explicit list.
Its members are tested separately, and the rational candidates are visited
in computable sorted order. The finite product occurs only in the proof that
a successful candidate exists. Constructing the actual comparison-minor list
and pricing each polynomial identity test are separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Test whether specializing the first coordinate preserves every listed
polynomial as a nonzero polynomial. -/
noncomputable def listFamilyFirstSpecializationNonzero
    {n : ℕ} {ι : Type*} (I : List ι)
    (P : ι → MvPolynomial (Fin (n + 1)) ℚ) (a : ℚ) : Bool :=
  (boundedAll (fun j => decide
    (Polynomial.eval (MvPolynomial.C a)
      (MvPolynomial.finSuccEquiv ℚ n (P j)) ≠ 0)) I).2

/-- Number of individual polynomial nonzero checks in one family test. -/
noncomputable def listFamilyFirstSpecializationMemberTests
    {n : ℕ} {ι : Type*} (I : List ι)
    (P : ι → MvPolynomial (Fin (n + 1)) ℚ) (a : ℚ) : Nat :=
  (boundedAll (fun j => decide
    (Polynomial.eval (MvPolynomial.C a)
      (MvPolynomial.finSuccEquiv ℚ n (P j)) ≠ 0)) I).1

/-- One family predicate inspects at most one polynomial per listed member. -/
theorem listFamilyFirstSpecializationMemberTests_le_length
    {n : ℕ} {ι : Type*} (I : List ι)
    (P : ι → MvPolynomial (Fin (n + 1)) ℚ) (a : ℚ) :
    listFamilyFirstSpecializationMemberTests I P a ≤ I.length := by
  exact boundedAll_tests_le_length _ I

/-- A counted scan of sorted rational candidates using the explicit minor list. -/
noncomputable def listFamilyFirstSpecializationScan
    {n : ℕ} {ι : Type*} (I : List ι)
    (P : ι → MvPolynomial (Fin (n + 1)) ℚ)
    (S : Finset ℚ) : Nat × Option ℚ :=
  boundedFirst (listFamilyFirstSpecializationNonzero I P) (S.sort (fun a b : ℚ => a ≤ b))

theorem listFamilyFirstSpecializationNonzero_eq_true_iff
    {n : ℕ} {ι : Type*} (I : List ι)
    (P : ι → MvPolynomial (Fin (n + 1)) ℚ) (a : ℚ) :
    listFamilyFirstSpecializationNonzero I P a = true ↔
      ∀ j ∈ I,
        Polynomial.eval (MvPolynomial.C a)
          (MvPolynomial.finSuccEquiv ℚ n (P j)) ≠ 0 := by
  simp [listFamilyFirstSpecializationNonzero, boundedAll_result_eq_all,
    List.all_eq_true]

/-- The outer scan evaluates at most one family predicate per rational
candidate. The inner family predicate examines at most `I.length` members. -/
theorem listFamilyFirstSpecializationScan_tests_le_card
    {n : ℕ} {ι : Type*} (I : List ι)
    (P : ι → MvPolynomial (Fin (n + 1)) ℚ)
    (S : Finset ℚ) :
    (listFamilyFirstSpecializationScan I P S).1 ≤ S.card := by
  calc
    (listFamilyFirstSpecializationScan I P S).1 ≤ (S.sort (fun a b : ℚ => a ≤ b)).length :=
      boundedFirst_tests_le_length (listFamilyFirstSpecializationNonzero I P) (S.sort (fun a b : ℚ => a ≤ b))
    _ = S.card := Finset.length_sort (fun a b : ℚ => a ≤ b)

/-- The explicit-list scan succeeds when the candidate grid is larger than
`d * I.length`, with `d` bounding each member's first-coordinate degree. -/
theorem listFamilyFirstSpecializationScan_success
    {n : ℕ} {ι : Type*} [DecidableEq ι] (I : List ι)
    (P : ι → MvPolynomial (Fin (n + 1)) ℚ)
    (hP : ∀ j ∈ I, P j ≠ 0)
    (d : ℕ) (hdeg : ∀ j ∈ I, (P j).degreeOf 0 ≤ d)
    (S : Finset ℚ) (hsize : d * I.length < S.card) :
    ∃ a : ℚ,
      (listFamilyFirstSpecializationScan I P S).2 = some a ∧
      a ∈ S ∧
      (∀ j ∈ I,
        Polynomial.eval (MvPolynomial.C a)
          (MvPolynomial.finSuccEquiv ℚ n (P j)) ≠ 0) ∧
      (listFamilyFirstSpecializationScan I P S).1 ≤ S.card := by
  let J : Finset ι := I.toFinset
  have hPJ : ∀ j ∈ J, P j ≠ 0 := by
    intro j hj
    exact hP j (by simpa [J] using hj)
  have hdegJ : ∀ j ∈ J, (P j).degreeOf 0 ≤ d := by
    intro j hj
    exact hdeg j (by simpa [J] using hj)
  have hsizeJ : d * J.card < S.card := by
    have hcard : J.card ≤ I.length := List.toFinset_card_le I
    exact (Nat.mul_le_mul_left d hcard).trans_lt hsize
  obtain ⟨a, haS, haJ⟩ :=
    exists_family_first_specialization J P hPJ d hdegJ S hsizeJ
  have haI : listFamilyFirstSpecializationNonzero I P a = true := by
    apply (listFamilyFirstSpecializationNonzero_eq_true_iff I P a).2
    intro j hj
    exact (familyFirstSpecializationNonzero_eq_true_iff J P a).mp haJ
      j (by simpa [J] using hj)
  have hex : ∃ b : ℚ, b ∈ (S.sort (fun a b : ℚ => a ≤ b)) ∧
      listFamilyFirstSpecializationNonzero I P b = true :=
    ⟨a, by simpa only [Finset.mem_sort] using haS, haI⟩
  obtain ⟨b, hbScan, hbMem, hbPred⟩ :=
    boundedFirst_success_of_exists
      (listFamilyFirstSpecializationNonzero I P) (S.sort (fun a b : ℚ => a ≤ b)) hex
  refine ⟨b, hbScan, by simpa only [Finset.mem_sort] using hbMem, ?_,
    listFamilyFirstSpecializationScan_tests_le_card I P S⟩
  exact (listFamilyFirstSpecializationNonzero_eq_true_iff I P b).mp hbPred

end FairDivision.FE
