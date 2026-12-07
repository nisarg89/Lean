import ArithmeticPrograms.WordPrograms.ComputablePolynomialSpecialization
import ArithmeticPrograms.Rational.FamilyRationalGridScan

/-!
# Counted executable sparse-polynomial grid scan

This is the direct-list version of the coordinatewise search, using
CompPoly's executable sparse polynomial representation and specialization.
The family and each rational candidate grid are explicit lists or finite
sets with a computable sort. The statements here count predicate calls;
coefficient bit-cost remains a separate obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Test every listed sparse polynomial after executable specialization of
the first variable. -/
def sparseFamilyFirstNonzero {n : ℕ} {ι : Type*} (I : List ι)
    (P : ι → CPoly.CMvPolynomial (n + 1) ℚ) (a : ℚ) : Bool :=
  (boundedAll (fun j => decide
    (CPoly.CMvPolynomial.partialEvalFirst a (P j) ≠ 0)) I).2

/-- Number of individual sparse-polynomial zero tests in one family test. -/
def sparseFamilyFirstMemberTests {n : ℕ} {ι : Type*} (I : List ι)
    (P : ι → CPoly.CMvPolynomial (n + 1) ℚ) (a : ℚ) : Nat :=
  (boundedAll (fun j => decide
    (CPoly.CMvPolynomial.partialEvalFirst a (P j) ≠ 0)) I).1

theorem sparseFamilyFirstMemberTests_le_length {n : ℕ} {ι : Type*}
    (I : List ι) (P : ι → CPoly.CMvPolynomial (n + 1) ℚ)
    (a : ℚ) :
    sparseFamilyFirstMemberTests I P a ≤ I.length := by
  exact boundedAll_tests_le_length _ I

/-- An explicit candidate scan. Its first component counts family tests. -/
def sparseFamilyFirstScan {n : ℕ} {ι : Type*} (I : List ι)
    (P : ι → CPoly.CMvPolynomial (n + 1) ℚ)
    (S : Finset ℚ) : Nat × Option ℚ :=
  boundedFirst (sparseFamilyFirstNonzero I P)
    (S.sort (fun a b : ℚ => a ≤ b))

theorem sparseFamilyFirstNonzero_eq_true_iff {n : ℕ} {ι : Type*}
    (I : List ι) (P : ι → CPoly.CMvPolynomial (n + 1) ℚ)
    (a : ℚ) :
    sparseFamilyFirstNonzero I P a = true ↔
      ∀ j ∈ I, CPoly.CMvPolynomial.partialEvalFirst a (P j) ≠ 0 := by
  simp [sparseFamilyFirstNonzero, boundedAll_result_eq_all, List.all_eq_true]

theorem sparseFamilyFirstScan_tests_le_card {n : ℕ} {ι : Type*}
    (I : List ι) (P : ι → CPoly.CMvPolynomial (n + 1) ℚ)
    (S : Finset ℚ) :
    (sparseFamilyFirstScan I P S).1 ≤ S.card := by
  calc
    (sparseFamilyFirstScan I P S).1 ≤
        (S.sort (fun a b : ℚ => a ≤ b)).length :=
      boundedFirst_tests_le_length (sparseFamilyFirstNonzero I P)
        (S.sort (fun a b : ℚ => a ≤ b))
    _ = S.card := Finset.length_sort (fun a b : ℚ => a ≤ b)

/-- Choose all valuation coordinates successively, specializing the
remaining sparse polynomials after every selected coordinate. -/
def sparseFamilyCoordinatewiseScan :
    (n : ℕ) → {ι : Type*} → List ι →
      (ι → CPoly.CMvPolynomial n ℚ) →
      (Fin n → Finset ℚ) → Nat × Option (Fin n → ℚ)
  | 0, _, _, _, _ => (0, some Fin.elim0)
  | n + 1, _, I, P, S =>
      let first := sparseFamilyFirstScan I P (S 0)
      match first.2 with
      | none => (first.1, none)
      | some a =>
          let Q : _ → CPoly.CMvPolynomial n ℚ :=
            fun j => CPoly.CMvPolynomial.partialEvalFirst a (P j)
          let rest := sparseFamilyCoordinatewiseScan n I Q
            (fun j => S j.succ)
          (first.1 + rest.1, rest.2.map (Fin.cons a))

/-- Each coordinate visits at most every candidate in its rational grid. -/
theorem sparseFamilyCoordinatewiseScan_tests_le_sum :
    ∀ (n : ℕ) {ι : Type*} (I : List ι)
      (P : ι → CPoly.CMvPolynomial n ℚ)
      (S : Fin n → Finset ℚ),
      (sparseFamilyCoordinatewiseScan n I P S).1 ≤
        ∑ i : Fin n, (S i).card := by
  intro n
  induction n with
  | zero =>
      intro ι I P S
      simp [sparseFamilyCoordinatewiseScan]
  | succ n ih =>
      intro ι I P S
      let first := sparseFamilyFirstScan I P (S 0)
      have hfirst : first.1 ≤ (S 0).card :=
        sparseFamilyFirstScan_tests_le_card I P (S 0)
      have hsum :
          (∑ i : Fin (n + 1), (S i).card) =
            (S 0).card + ∑ i : Fin n, (S i.succ).card := by
        simp [Fin.sum_univ_succ]
      cases hresult : first.2 with
      | none =>
          rw [hsum]
          simpa [sparseFamilyCoordinatewiseScan, first, hresult] using
            (le_trans hfirst (Nat.le_add_right _ _))
      | some a =>
          let Q : ι → CPoly.CMvPolynomial n ℚ :=
            fun j => CPoly.CMvPolynomial.partialEvalFirst a (P j)
          have hrest := ih I Q (fun i => S i.succ)
          rw [hsum]
          simpa [sparseFamilyCoordinatewiseScan, first, hresult, Q] using
            (Nat.add_le_add hfirst hrest)

end FairDivision.FE
