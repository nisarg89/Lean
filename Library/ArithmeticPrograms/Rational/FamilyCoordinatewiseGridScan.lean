import ArithmeticPrograms.Rational.ListFamilyGridSearch

/-!
# Direct coordinatewise scan of a finite polynomial family

The search specializes each member of a finite family separately.
A product polynomial occurs only in the proof that a successful candidate
exists; it is not built by the search. The family is supplied as an explicit list, so no choice-based `Finset.toList`
occurs in the search. The recorded count is the number of family-predicate
calls. Each such call inspects at most `I.length` members.
This still leaves coefficient representation and bit complexity open.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Choose the valuation coordinates successively, preserving every member
of a finite polynomial family as a nonzero polynomial. -/
noncomputable def familyCoordinatewiseGridScan :
    (n : ℕ) → {ι : Type*} → List ι →
      (ι → MvPolynomial (Fin n) ℚ) →
      (Fin n → Finset ℚ) → Nat × Option (Fin n → ℚ)
  | 0, _, _, _, _ => (0, some Fin.elim0)
  | n + 1, _, I, P, S =>
      let first := listFamilyFirstSpecializationScan I P (S 0)
      match first.2 with
      | none => (first.1, none)
      | some a =>
          let Q : _ → MvPolynomial (Fin n) ℚ :=
            fun j => Polynomial.eval (MvPolynomial.C a)
              (MvPolynomial.finSuccEquiv ℚ n (P j))
          let rest := familyCoordinatewiseGridScan n I Q
            (fun j => S j.succ)
          (first.1 + rest.1, rest.2.map (Fin.cases a))

/-- The search invokes the finite-family specialization predicate at most
once per candidate grid value in each coordinate. -/
theorem familyCoordinatewiseGridScan_tests_le_sum :
    ∀ (n : ℕ) {ι : Type*} (I : List ι)
      (P : ι → MvPolynomial (Fin n) ℚ)
      (S : Fin n → Finset ℚ),
      (familyCoordinatewiseGridScan n I P S).1 ≤
        ∑ i : Fin n, (S i).card := by
  intro n
  induction n with
  | zero =>
      intro ι I P S
      simp [familyCoordinatewiseGridScan]
  | succ n ih =>
      intro ι I P S
      let first := listFamilyFirstSpecializationScan I P (S 0)
      have hfirst : first.1 ≤ (S 0).card :=
        listFamilyFirstSpecializationScan_tests_le_card I P (S 0)
      have hsum :
          (∑ i : Fin (n + 1), (S i).card) =
            (S 0).card + ∑ i : Fin n, (S i.succ).card := by
        simp [Fin.sum_univ_succ]
      cases hresult : first.2 with
      | none =>
          rw [hsum]
          simpa [familyCoordinatewiseGridScan, first, hresult] using
            (le_trans hfirst (Nat.le_add_right _ _))
      | some a =>
          let Q : ι → MvPolynomial (Fin n) ℚ :=
            fun j => Polynomial.eval (MvPolynomial.C a)
              (MvPolynomial.finSuccEquiv ℚ n (P j))
          have hrest := ih I Q (fun i => S i.succ)
          rw [hsum]
          simpa [familyCoordinatewiseGridScan, first, hresult, Q] using
            (Nat.add_le_add hfirst hrest)

/-- If every coordinate grid has more than `d*|I|` values and each member
has degree at most `d` in every coordinate, the direct family scan finds a
point where all members evaluate nonzero. -/
theorem familyCoordinatewiseGridScan_success :
    ∀ (n : ℕ) {ι : Type*} [DecidableEq ι] (I : List ι)
      (P : ι → MvPolynomial (Fin n) ℚ)
      (hP : ∀ j ∈ I, P j ≠ 0)
      (d : ℕ) (hdeg : ∀ j ∈ I, ∀ k, (P j).degreeOf k ≤ d)
      (S : Fin n → Finset ℚ)
      (hsize : ∀ k, d * I.length < (S k).card),
      ∃ z : Fin n → ℚ,
        (familyCoordinatewiseGridScan n I P S).2 = some z ∧
        (∀ k, z k ∈ S k) ∧
        (∀ j ∈ I, MvPolynomial.eval z (P j) ≠ 0) := by
  intro n
  induction n with
  | zero =>
      intro ι inst I P hP d hdeg S hsize
      refine ⟨Fin.elim0, rfl, ?_, ?_⟩
      · intro i
        exact i.elim0
      · intro j hj
        have hPj : P j ≠ 0 := hP j hj
        rw [(P j).eq_C_of_isEmpty] at hPj ⊢
        simpa using hPj
  | succ n ih =>
      intro ι inst I P hP d hdeg S hsize
      obtain ⟨a, haScan, haS, haNonzero, _⟩ :=
        listFamilyFirstSpecializationScan_success I P hP d
          (by intro j hj; exact hdeg j hj 0)
          (S 0) (hsize 0)
      let Q : ι → MvPolynomial (Fin n) ℚ :=
        fun j => Polynomial.eval (MvPolynomial.C a)
          (MvPolynomial.finSuccEquiv ℚ n (P j))
      have hQ : ∀ j ∈ I, Q j ≠ 0 := by
        intro j hj
        exact haNonzero j hj
      have hQdeg : ∀ j ∈ I, ∀ k, (Q j).degreeOf k ≤ d := by
        intro j hj k
        exact (degreeOf_first_specialization_le (P j) a k).trans
          (hdeg j hj k.succ)
      obtain ⟨z, hzScan, hzGrid, hzNonzero⟩ :=
        ih I Q hQ d hQdeg (fun k => S k.succ)
          (by intro k; exact hsize k.succ)
      refine ⟨Fin.cases a z, ?_, ?_, ?_⟩
      · simp [familyCoordinatewiseGridScan, haScan, hzScan, Q]
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact haS
        · intro k
          exact hzGrid k
      · intro j hj
        have hident : MvPolynomial.eval z (Q j) =
            MvPolynomial.eval (Fin.cases a z) (P j) := by
          simpa [Q, MvPolynomial.eval_C] using
            (MvPolynomial.eval_polynomial_eval_finSuccEquiv
              (x := z) (P j) (MvPolynomial.C a))
        exact hident ▸ hzNonzero j hj

/-- The concrete grid makes at most `n*(d*|I|+1)` family-predicate calls;
each call checks at most `|I|` specialized minors. -/
theorem familyCoordinatewiseGridScan_integer_success
    {n : ℕ} {ι : Type*} [DecidableEq ι] (I : List ι)
    (P : ι → MvPolynomial (Fin n) ℚ)
    (hP : ∀ j ∈ I, P j ≠ 0)
    (d : ℕ) (hdeg : ∀ j ∈ I, ∀ k, (P j).degreeOf k ≤ d) :
    ∃ z : Fin n → ℚ,
      (familyCoordinatewiseGridScan n I P
        (fun _ => positiveIntegerGrid (d * I.length + 1))).2 = some z ∧
      (∀ k, z k ∈ positiveIntegerGrid (d * I.length + 1)) ∧
      (∀ j ∈ I, MvPolynomial.eval z (P j) ≠ 0) ∧
      (familyCoordinatewiseGridScan n I P
        (fun _ => positiveIntegerGrid (d * I.length + 1))).1 ≤
        n * (d * I.length + 1) := by
  obtain ⟨z, hzScan, hzGrid, hzNonzero⟩ :=
    familyCoordinatewiseGridScan_success n I P hP d hdeg
      (fun _ => positiveIntegerGrid (d * I.length + 1))
      (by intro k; rw [card_positiveIntegerGrid]; exact Nat.lt_succ_self _)
  refine ⟨z, hzScan, hzGrid, hzNonzero, ?_⟩
  simpa [card_positiveIntegerGrid, Finset.sum_const,
    Fintype.card_fin, Nat.mul_comm] using
    (familyCoordinatewiseGridScan_tests_le_sum n I P
      (fun _ => positiveIntegerGrid (d * I.length + 1)))

end FairDivision.FE
