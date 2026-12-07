import ArithmeticPrograms.Rational.ComputableFamilyGridScan

/-!
# Correctness of the executable sparse coordinate scan

The existence argument is inherited from the already compiled mathematical
Mathlib-polynomial grid proof. The actual scan uses only CompPoly's executable
partial specialization and equality test, with an explicit input family.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A sufficiently large rational grid contains a candidate at which every
listed sparse polynomial remains nonzero after first-coordinate specialization. -/
theorem sparseFamilyFirstScan_success {n : ℕ} {ι : Type*}
    [DecidableEq ι] (I : List ι)
    (P : ι → CPoly.CMvPolynomial (n + 1) ℚ)
    (hP : ∀ j ∈ I, CPoly.fromCMvPolynomial (P j) ≠ 0)
    (d : ℕ)
    (hdeg : ∀ j ∈ I,
      (CPoly.fromCMvPolynomial (P j)).degreeOf 0 ≤ d)
    (S : Finset ℚ) (hsize : d * I.length < S.card) :
    ∃ a : ℚ,
      (sparseFamilyFirstScan I P S).2 = some a ∧
      a ∈ S ∧
      (∀ j ∈ I, CPoly.CMvPolynomial.partialEvalFirst a (P j) ≠ 0) ∧
      (sparseFamilyFirstScan I P S).1 ≤ S.card := by
  obtain ⟨a, _, haS, haMath, _⟩ :=
    listFamilyFirstSpecializationScan_success I
      (fun j => CPoly.fromCMvPolynomial (P j)) hP d hdeg S hsize
  have haPred : sparseFamilyFirstNonzero I P a = true := by
    apply (sparseFamilyFirstNonzero_eq_true_iff I P a).2
    intro j hj hz
    have hforward :
        CPoly.fromCMvPolynomial
          (CPoly.CMvPolynomial.partialEvalFirst a (P j)) ≠ 0 := by
      rw [fromCMvPolynomial_partialEvalFirst]
      exact haMath j hj
    exact hforward (by simp [hz, CPoly.map_zero])
  have hex : ∃ b : ℚ,
      b ∈ S.sort (fun x y : ℚ => x ≤ y) ∧
      sparseFamilyFirstNonzero I P b = true :=
    ⟨a, by simpa only [Finset.mem_sort] using haS, haPred⟩
  obtain ⟨b, hbScan, hbMem, hbPred⟩ :=
    boundedFirst_success_of_exists
      (sparseFamilyFirstNonzero I P)
      (S.sort (fun x y : ℚ => x ≤ y)) hex
  refine ⟨b, hbScan, by simpa only [Finset.mem_sort] using hbMem,
    ?_, sparseFamilyFirstScan_tests_le_card I P S⟩
  exact (sparseFamilyFirstNonzero_eq_true_iff I P b).mp hbPred

/-- With a grid exceeding `d*|I|` in each coordinate, the sparse algorithm
returns a point where every listed polynomial evaluates nonzero. -/
theorem sparseFamilyCoordinatewiseScan_success :
    ∀ (n : ℕ) {ι : Type*} [DecidableEq ι] (I : List ι)
      (P : ι → CPoly.CMvPolynomial n ℚ)
      (hP : ∀ j ∈ I, CPoly.fromCMvPolynomial (P j) ≠ 0)
      (d : ℕ)
      (hdeg : ∀ j ∈ I, ∀ k,
        (CPoly.fromCMvPolynomial (P j)).degreeOf k ≤ d)
      (S : Fin n → Finset ℚ)
      (hsize : ∀ k, d * I.length < (S k).card),
      ∃ z : Fin n → ℚ,
        (sparseFamilyCoordinatewiseScan n I P S).2 = some z ∧
        (∀ k, z k ∈ S k) ∧
        (∀ j ∈ I, (P j).eval z ≠ 0) := by
  intro n
  induction n with
  | zero =>
      intro ι inst I P hP d hdeg S hsize
      refine ⟨Fin.elim0, rfl, ?_, ?_⟩
      · intro i
        exact i.elim0
      · intro j hj
        have hPj := hP j hj
        rw [(CPoly.fromCMvPolynomial (P j)).eq_C_of_isEmpty] at hPj
        have hEval :
            MvPolynomial.eval Fin.elim0 (CPoly.fromCMvPolynomial (P j)) ≠ 0 := by
          rw [(CPoly.fromCMvPolynomial (P j)).eq_C_of_isEmpty]
          simpa using hPj
        simpa only [CPoly.eval_equiv] using hEval
  | succ n ih =>
      intro ι inst I P hP d hdeg S hsize
      obtain ⟨a, haScan, haS, haNonzero, _⟩ :=
        sparseFamilyFirstScan_success I P hP d
          (by intro j hj; exact hdeg j hj 0)
          (S 0) (hsize 0)
      let Q : ι → CPoly.CMvPolynomial n ℚ :=
        fun j => CPoly.CMvPolynomial.partialEvalFirst a (P j)
      have hQ : ∀ j ∈ I, CPoly.fromCMvPolynomial (Q j) ≠ 0 := by
        intro j hj hz
        apply haNonzero j hj
        apply CPoly.fromCMvPolynomial_injective
        simpa [Q, CPoly.map_zero] using hz
      have hQdeg : ∀ j ∈ I, ∀ k,
          (CPoly.fromCMvPolynomial (Q j)).degreeOf k ≤ d := by
        intro j hj k
        change (CPoly.fromCMvPolynomial
          (CPoly.CMvPolynomial.partialEvalFirst a (P j))).degreeOf k ≤ d
        rw [fromCMvPolynomial_partialEvalFirst]
        exact (degreeOf_first_specialization_le
          (CPoly.fromCMvPolynomial (P j)) a k).trans
          (hdeg j hj k.succ)
      obtain ⟨z, hzScan, hzGrid, hzNonzero⟩ :=
        ih I Q hQ d hQdeg (fun k => S k.succ)
          (by intro k; exact hsize k.succ)
      refine ⟨Fin.cons a z, ?_, ?_, ?_⟩
      · simp [sparseFamilyCoordinatewiseScan, haScan, hzScan, Q]
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact haS
        · intro k
          exact hzGrid k
      · intro j hj
        have h := hzNonzero j hj
        change (CPoly.CMvPolynomial.partialEvalFirst a (P j)).eval z ≠ 0 at h
        rw [CPoly.CMvPolynomial.partialEvalFirst_eval] at h
        exact h

end FairDivision.FE
