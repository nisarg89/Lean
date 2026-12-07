import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.WeakInequalityBasisSearch
import Mathlib.Data.Finset.Sort

/-!
# Exact weak-inequality scan for structured finite row families

The FE comparison and divisible programs use finite tagged row types. Their
canonical linear order gives an executable numbering of rows, so the
Fin-indexed exact basis scan applies without a noncomputable choice of an
equivalence. This bridge inherits the scan's qualitative correctness and
its current determinant-cost limitation.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Increasing, constructive numbering of any finite linearly ordered row
type. -/
def weakRowEquiv (I : Type*) [LinearOrder I] [Fintype I] :
    Fin (Fintype.card I) ≃ I :=
  (Fintype.orderIsoFinOfCardEq I rfl).toEquiv

/-- Numbered rows of a rational weak-inequality system. -/
def weakRowMatrix {I : Type*} [LinearOrder I] [Fintype I]
    {c : ℕ} (A : I → Fin c → ℚ) :
    Matrix (Fin (Fintype.card I)) (Fin c) ℚ :=
  fun k j => A (weakRowEquiv I k) j

/-- Numbered right-hand sides. -/
def weakRowRhs {I : Type*} [LinearOrder I] [Fintype I]
    (b : I → ℚ) : Fin (Fintype.card I) → ℚ :=
  fun k => b (weakRowEquiv I k)

/-- Exact Boolean scan for finite ordered rational weak-inequality rows. -/
def weakFiniteRowSearch {I : Type*} [LinearOrder I] [Fintype I]
    {c : ℕ} (A : I → Fin c → ℚ) (b : I → ℚ) : Bool :=
  weakFeasibilitySearch (weakRowMatrix A) (weakRowRhs b)

/-- The finite-row scanner is sound and complete as an exact decision
procedure. This theorem makes no polynomial bit-time claim. -/
theorem weakFiniteRowSearch_correct {I : Type*}
    [LinearOrder I] [Fintype I] {c : ℕ}
    (A : I → Fin c → ℚ) (b : I → ℚ) :
    weakFiniteRowSearch A b = true ↔
      ∃ x : Fin c → ℚ, ∀ i : I,
        b i ≤ ∑ j : Fin c, A i j * x j := by
  change weakFeasibilitySearch (weakRowMatrix A) (weakRowRhs b) = true ↔ _
  rw [weakFeasibilitySearch_correct]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    intro i
    obtain ⟨k, rfl⟩ := (weakRowEquiv I).surjective i
    exact hx k
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    intro k
    exact hx (weakRowEquiv I k)

/-- Constructive increasing numbering of an arbitrary finite ordered
variable type. -/
def weakColumnEquiv (J : Type*) [LinearOrder J] [Fintype J] :
    Fin (Fintype.card J) ≃ J :=
  (Fintype.orderIsoFinOfCardEq J rfl).toEquiv

/-- Number both the constraint rows and variables of a finite rational
weak-inequality system. -/
def weakFiniteMatrix {I J : Type*}
    [LinearOrder I] [Fintype I]
    [LinearOrder J] [Fintype J]
    (A : I → J → ℚ) :
    Matrix (Fin (Fintype.card I)) (Fin (Fintype.card J)) ℚ :=
  fun k l => A (weakRowEquiv I k) (weakColumnEquiv J l)

/-- Exact Boolean search for rational weak inequalities on structured
finite row and variable types. -/
def weakFiniteSearch {I J : Type*}
    [LinearOrder I] [Fintype I]
    [LinearOrder J] [Fintype J]
    (A : I → J → ℚ) (b : I → ℚ) : Bool :=
  weakFeasibilitySearch (weakFiniteMatrix A) (weakRowRhs b)

/-- Exact soundness and completeness after constructive reindexing of both
rows and variables. -/
theorem weakFiniteSearch_correct {I J : Type*}
    [LinearOrder I] [Fintype I]
    [LinearOrder J] [Fintype J]
    (A : I → J → ℚ) (b : I → ℚ) :
    weakFiniteSearch A b = true ↔
      ∃ x : J → ℚ, ∀ i : I,
        b i ≤ ∑ j : J, A i j * x j := by
  change weakFeasibilitySearch (weakFiniteMatrix A) (weakRowRhs b) = true ↔ _
  rw [weakFeasibilitySearch_correct]
  constructor
  · rintro ⟨y, hy⟩
    let x : J → ℚ := y ∘ (weakColumnEquiv J).symm
    refine ⟨x, ?_⟩
    intro i
    obtain ⟨k, rfl⟩ := (weakRowEquiv I).surjective i
    have hsum :
        (∑ l : Fin (Fintype.card J),
          A (weakRowEquiv I k) (weakColumnEquiv J l) * y l) =
        ∑ j : J, A (weakRowEquiv I k) j * x j := by
      simpa [x, Function.comp_def] using
        (Equiv.sum_comp (weakColumnEquiv J)
          (fun j : J => A (weakRowEquiv I k) j * x j))
    change b (weakRowEquiv I k) ≤
      ∑ j : J, A (weakRowEquiv I k) j * x j
    rw [← hsum]
    exact hy k
  · rintro ⟨x, hx⟩
    let y : Fin (Fintype.card J) → ℚ := x ∘ weakColumnEquiv J
    refine ⟨y, ?_⟩
    intro k
    change b (weakRowEquiv I k) ≤
      ∑ l : Fin (Fintype.card J),
        A (weakRowEquiv I k) (weakColumnEquiv J l) * y l
    have hsum :
        (∑ l : Fin (Fintype.card J),
          A (weakRowEquiv I k) (weakColumnEquiv J l) * y l) =
        ∑ j : J, A (weakRowEquiv I k) j * x j := by
      simpa [y, Function.comp_def] using
        (Equiv.sum_comp (weakColumnEquiv J)
          (fun j : J => A (weakRowEquiv I k) j * x j))
    rw [hsum]
    exact hx (weakRowEquiv I k)

end FairDivision.FE
