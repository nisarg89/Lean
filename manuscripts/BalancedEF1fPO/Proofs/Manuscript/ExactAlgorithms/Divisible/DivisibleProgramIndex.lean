import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleProgramRowDecoder
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Basis.WeakInequalityIndexedWitness

/-!
# Explicit numbering of divisible-program rows and variables

The seven tagged families of weak constraints are encoded as a nested sum of
finite products. Standard finite-sum and finite-product equivalences then
supply an executable numbering for the exact rational witness scanner.
-/

set_option autoImplicit false

namespace FairDivision.FE

abbrev DivisibleRowCode (n m : ℕ) :=
  (Fin n × Fin m) ⊕
    (Fin m ⊕
      (Fin m ⊕
        (Fin n ⊕
          (Fin n ⊕
            ((Fin n × Fin n) ⊕ (Fin n × Fin m))))))

/-- The seven constructors are a nested sum of finite product types. -/
def divisibleRowCodeEquiv (n m : ℕ) :
    DivisibleProgramRow n m ≃ DivisibleRowCode n m where
  toFun
    | .nonneg i g => .inl (i, g)
    | .columnLower g => .inr (.inl g)
    | .columnUpper g => .inr (.inr (.inl g))
    | .rowLower i => .inr (.inr (.inr (.inl i)))
    | .rowUpper i => .inr (.inr (.inr (.inr (.inl i))))
    | .envy i j => .inr (.inr (.inr (.inr (.inr (.inl (i, j))))))
    | .supported i g =>
        .inr (.inr (.inr (.inr (.inr (.inr (i, g))))))
  invFun
    | .inl (i, g) => .nonneg i g
    | .inr (.inl g) => .columnLower g
    | .inr (.inr (.inl g)) => .columnUpper g
    | .inr (.inr (.inr (.inl i))) => .rowLower i
    | .inr (.inr (.inr (.inr (.inl i)))) => .rowUpper i
    | .inr (.inr (.inr (.inr (.inr (.inl (i, j)))))) => .envy i j
    | .inr (.inr (.inr (.inr (.inr (.inr (i, g)))))) => .supported i g
  left_inv := by
    intro row
    cases row <;> rfl
  right_inv := by
    intro code
    rcases code with a | code
    · rcases a with ⟨i, g⟩
      rfl
    rcases code with g | code
    · rfl
    rcases code with g | code
    · rfl
    rcases code with i | code
    · rfl
    rcases code with i | code
    · rfl
    rcases code with a | a
    · rcases a with ⟨i, j⟩
      rfl
    · rcases a with ⟨i, g⟩
      rfl

private def divisibleRowTail6 (n m : ℕ) :
    ((Fin n × Fin n) ⊕ (Fin n × Fin m)) ≃ Fin (n * n + n * m) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

private def divisibleRowTail5 (n m : ℕ) :
    (Fin n ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin m))) ≃
      Fin (n + (n * n + n * m)) :=
  (Equiv.sumCongr (Equiv.refl _) (divisibleRowTail6 n m)).trans
    finSumFinEquiv

private def divisibleRowTail4 (n m : ℕ) :
    (Fin n ⊕ (Fin n ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin m)))) ≃
      Fin (n + (n + (n * n + n * m))) :=
  (Equiv.sumCongr (Equiv.refl _) (divisibleRowTail5 n m)).trans
    finSumFinEquiv

private def divisibleRowTail3 (n m : ℕ) :
    (Fin m ⊕ (Fin n ⊕
      (Fin n ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin m))))) ≃
      Fin (m + (n + (n + (n * n + n * m)))) :=
  (Equiv.sumCongr (Equiv.refl _) (divisibleRowTail4 n m)).trans
    finSumFinEquiv

private def divisibleRowTail2 (n m : ℕ) :
    (Fin m ⊕ (Fin m ⊕ (Fin n ⊕
      (Fin n ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin m)))))) ≃
      Fin (m + (m + (n + (n + (n * n + n * m))))) :=
  (Equiv.sumCongr (Equiv.refl _) (divisibleRowTail3 n m)).trans
    finSumFinEquiv

/-- Explicit row numbering; the domain cardinality is written in the same
nested form as the seven row families. -/
def divisibleRowFinEquiv (n m : ℕ) :
    Fin (n * m + (m + (m + (n + (n + (n * n + n * m)))))) ≃
      DivisibleProgramRow n m :=
  ((divisibleRowCodeEquiv n m).trans
    ((Equiv.sumCongr finProdFinEquiv (divisibleRowTail2 n m)).trans
      finSumFinEquiv)).symm

/-- Exact rational search for all seven supported-face constraint families. -/
def divisibleProgramWitnessSearch {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ) :
    Option ((Fin n × Fin m) → ℚ) :=
  weakIndexedWitnessSearch
    (divisibleRowFinEquiv n m) finProdFinEquiv.symm
    (divisibleProgramA v β ζ) (divisibleProgramB β ζ)

/-- Every returned vector satisfies the manuscript's supported-face weak
inequalities. -/
theorem divisibleProgramWitnessSearch_sound {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (x : (Fin n × Fin m) → ℚ)
    (hx : divisibleProgramWitnessSearch v β ζ = some x) :
    ∀ row : DivisibleProgramRow n m,
      divisibleProgramB β ζ row ≤
        ∑ k : Fin n × Fin m, divisibleProgramA v β ζ row k * x k := by
  exact weakIndexedWitnessSearch_sound
    (divisibleRowFinEquiv n m) finProdFinEquiv.symm
    (divisibleProgramA v β ζ) (divisibleProgramB β ζ) x hx

/-- The rational vector returned by the scanner is an equal-mass,
envy-free allocation supported on the selected comparison face. -/
theorem divisibleProgramWitnessSearch_face {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (x : (Fin n × Fin m) → ℚ)
    (hx : divisibleProgramWitnessSearch v β ζ = some x) :
    RationalDivisibleFaceFeasible v β ζ (fun i g => x (i, g)) :=
  rationalDivisibleFaceFeasible_of_program_rows v β ζ x
    (divisibleProgramWitnessSearch_sound v β ζ x hx)

/-- Rational feasibility makes the exact search return a witness. -/
theorem divisibleProgramWitnessSearch_complete {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (x : (Fin n × Fin m) → ℚ)
    (hx : ∀ row : DivisibleProgramRow n m,
      divisibleProgramB β ζ row ≤
        ∑ k : Fin n × Fin m, divisibleProgramA v β ζ row k * x k) :
    divisibleProgramWitnessSearch v β ζ ≠ none := by
  exact weakIndexedWitnessSearch_complete
    (divisibleRowFinEquiv n m) finProdFinEquiv.symm
    (divisibleProgramA v β ζ) (divisibleProgramB β ζ) x hx

/-- The exact scanner returns a rational witness whenever a real
equal-mass, envy-free allocation is supported on the selected rational
comparison face. -/
theorem divisibleProgramWitnessSearch_of_real_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (x : Fin n → Fin m → ℝ)
    (hmass : IsEqualMassFractional x)
    (hef : IsDivisibleEF (fun i g => (v i g : ℝ)) x)
    (hsupport : IsSupportedFace (fun i g => (v i g : ℝ))
      (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)) x) :
    divisibleProgramWitnessSearch v β ζ ≠ none := by
  classical
  obtain ⟨z, _, hz⟩ :=
    exists_rational_sign_pattern_with_weak_bounds_finite
      (I := Fin 0) (J := DivisibleProgramRow n m)
      (C := Fin n × Fin m)
      (fun i => i.elim0) (fun i => i.elim0)
      (divisibleProgramA v β ζ) (divisibleProgramB β ζ)
      (fun k => x k.1 k.2)
      (by intro i; exact i.elim0)
      (divisibleProgram_real_feasible v β ζ x hmass hef hsupport)
  exact divisibleProgramWitnessSearch_complete v β ζ z hz

/-- A real supported-face solution yields an actual returned rational
vector satisfying every program row. -/
theorem exists_divisibleProgramWitness_of_real_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (x : Fin n → Fin m → ℝ)
    (hmass : IsEqualMassFractional x)
    (hef : IsDivisibleEF (fun i g => (v i g : ℝ)) x)
    (hsupport : IsSupportedFace (fun i g => (v i g : ℝ))
      (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)) x) :
    ∃ y : (Fin n × Fin m) → ℚ,
      divisibleProgramWitnessSearch v β ζ = some y ∧
      ∀ row : DivisibleProgramRow n m,
        divisibleProgramB β ζ row ≤
          ∑ k : Fin n × Fin m, divisibleProgramA v β ζ row k * y k := by
  have hne := divisibleProgramWitnessSearch_of_real_feasible
    v β ζ x hmass hef hsupport
  cases h : divisibleProgramWitnessSearch v β ζ with
  | none => exact (hne h).elim
  | some y =>
      exact ⟨y, rfl, divisibleProgramWitnessSearch_sound v β ζ y h⟩

/-- The exact scanner produces an allocation on every nonempty rational
supported face arising from a real equal-mass envy-free solution. -/
theorem exists_divisibleProgramWitnessFace_of_real_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (x : Fin n → Fin m → ℝ)
    (hmass : IsEqualMassFractional x)
    (hef : IsDivisibleEF (fun i g => (v i g : ℝ)) x)
    (hsupport : IsSupportedFace (fun i g => (v i g : ℝ))
      (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)) x) :
    ∃ y : (Fin n × Fin m) → ℚ,
      divisibleProgramWitnessSearch v β ζ = some y ∧
      RationalDivisibleFaceFeasible v β ζ (fun i g => y (i, g)) := by
  obtain ⟨y, hy, _⟩ := exists_divisibleProgramWitness_of_real_feasible
    v β ζ x hmass hef hsupport
  exact ⟨y, hy, divisibleProgramWitnessSearch_face v β ζ y hy⟩

end FairDivision.FE
