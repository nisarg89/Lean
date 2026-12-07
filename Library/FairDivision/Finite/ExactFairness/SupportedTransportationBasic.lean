import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Finite column-stochastic transportation data

This is the shared linear-algebra core for support-preserving row
balancing. It keeps the chosen perfect matching as an explicit
finite equivalence so its diagonal entries are allowed edges.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- A nonnegative square matrix whose columns each have unit mass. -/
def IsColumnStochastic {n : ℕ} (Y : Fin n → Fin n → ℝ) : Prop :=
  (∀ i g, 0 ≤ Y i g) ∧ ∀ g, (∑ i : Fin n, Y i g) = 1

/-- The mass assigned to one row. -/
def rowMass {n : ℕ} (Y : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ g : Fin n, Y i g

/-- Reindex good columns by the agent selected by a perfect matching. -/
def matchingColumnReindex {n : ℕ} (f : Fin n ≃ Fin n)
    (Y : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  Y i (f.symm j)

/-- Reindexing by a matching preserves nonnegative entries and unit
column sums. -/
theorem matchingColumnReindex_columnStochastic {n : ℕ}
    (f : Fin n ≃ Fin n) (Y : Fin n → Fin n → ℝ)
    (hY : IsColumnStochastic Y) :
    IsColumnStochastic (matchingColumnReindex f Y) := by
  refine ⟨?_, ?_⟩
  · intro i j
    exact hY.1 i (f.symm j)
  · intro j
    exact hY.2 (f.symm j)

/-- Column reindexing does not change any row's total mass. -/
theorem matchingColumnReindex_rowMass {n : ℕ}
    (f : Fin n ≃ Fin n) (Y : Fin n → Fin n → ℝ) (i : Fin n) :
    rowMass (matchingColumnReindex f Y) i = rowMass Y i := by
  unfold rowMass matchingColumnReindex
  exact Equiv.sum_comp f.symm (fun g => Y i g)

/-- A matrix has support inside an allowed bipartite relation. -/
def SupportedOn {n : ℕ} (E : Fin n → Fin n → Prop)
    (Y : Fin n → Fin n → ℝ) : Prop :=
  ∀ i g, Y i g ≠ 0 → E i g

/-- Reindexing transports source support to the corresponding
row-to-row relation. -/
theorem matchingColumnReindex_supported {n : ℕ}
    (E : Fin n → Fin n → Prop) (f : Fin n ≃ Fin n)
    (Y : Fin n → Fin n → ℝ) (hY : SupportedOn E Y) :
    SupportedOn (fun i j => E i (f.symm j))
      (matchingColumnReindex f Y) := by
  intro i j hij
  exact hY i (f.symm j) hij

/-- The diagonal entry in matching coordinates is always allowed when
the matching itself uses allowed edges. -/
theorem matchingColumnReindex_diagonalAllowed {n : ℕ}
    (E : Fin n → Fin n → Prop) (f : Fin n ≃ Fin n)
    (hf : ∀ g, E (f g) g) (j : Fin n) :
    E j (f.symm j) := by
  simpa using hf (f.symm j)

end FairDivision.Finite
