import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTLinearSystem
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.LaxFiniteLPAdapter

/-!
# Fixed-active KKT as a nonnegative rational LP

Every unrestricted KKT coordinate is represented by the difference of two
nonnegative coordinates. A fixed active-set weak KKT system then becomes a
zero-objective `Lax109476.LinearProgram.Program ℚ`. The equivalences here are
finite mathematical equivalences; a costed construction and index encoding
are separate algorithmic obligations.
-/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.FE

open Lax109476.LinearProgram

/-- Two nonnegative coordinates for each unrestricted KKT coordinate. -/
abbrev FiniteKKTSplitColumn (V R : Type*) (active : Finset R) :=
  FiniteKKTColumn V R active ⊕ FiniteKKTColumn V R active

/-- The positive copy has the original coefficient and the negative copy
has its negation. `toLaxProgram` subsequently negates the entire row to
obtain an upper-bound LP inequality. -/
def finiteKKTSplitMatrix
    {V R : Type*} [DecidableEq V] [DecidableEq R]
    (Q : V → ℚ) (A : R → V → ℚ) (active : Finset R) :
    FiniteKKTRow V R active → FiniteKKTSplitColumn V R active → ℚ
  | row, .inl col => finiteKKTMatrix Q A active row col
  | row, .inr col => -finiteKKTMatrix Q A active row col

/-- Recover unrestricted KKT coordinates from a split LP point. -/
def finiteKKTUnsplitPoint
    {V R : Type*} (active : Finset R)
    (u : FiniteKKTSplitColumn V R active → ℚ) :
    FiniteKKTColumn V R active → ℚ :=
  fun col => u (.inl col) - u (.inr col)

/-- Canonically split each unrestricted rational coordinate. -/
def finiteKKTSplitPoint
    {V R : Type*} (active : Finset R)
    (z : FiniteKKTColumn V R active → ℚ) :
    FiniteKKTSplitColumn V R active → ℚ
  | .inl col => max (z col) 0
  | .inr col => max (-z col) 0

/-- The split matrix has exactly the original weak-system row value. -/
theorem finiteKKTSplitMatrix_sum
    {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    (Q : V → ℚ) (A : R → V → ℚ) (active : Finset R)
    (u : FiniteKKTSplitColumn V R active → ℚ)
    (row : FiniteKKTRow V R active) :
    (∑ s : FiniteKKTSplitColumn V R active,
      finiteKKTSplitMatrix Q A active row s * u s) =
      ∑ col : FiniteKKTColumn V R active,
        finiteKKTMatrix Q A active row col *
          finiteKKTUnsplitPoint active u col := by
  classical
  calc
    _ = (∑ col : FiniteKKTColumn V R active,
          finiteKKTMatrix Q A active row col * u (.inl col)) -
        (∑ col : FiniteKKTColumn V R active,
          finiteKKTMatrix Q A active row col * u (.inr col)) := by
      simp [finiteKKTSplitMatrix, Fintype.sum_sum_type,
        neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro col _
      simp only [finiteKKTUnsplitPoint]
      ring

/-- The split encoding is coordinatewise nonnegative. -/
theorem finiteKKTSplitPoint_nonneg
    {V R : Type*} (active : Finset R)
    (z : FiniteKKTColumn V R active → ℚ) :
    ∀ s : FiniteKKTSplitColumn V R active,
      0 ≤ finiteKKTSplitPoint active z s := by
  intro s
  cases s <;> simp [finiteKKTSplitPoint]

/-- Splitting and then decoding recovers the exact rational point. -/
theorem finiteKKTUnsplitPoint_split
    {V R : Type*} (active : Finset R)
    (z : FiniteKKTColumn V R active → ℚ) :
    finiteKKTUnsplitPoint active (finiteKKTSplitPoint active z) = z := by
  funext col
  change max (z col) 0 - max (-z col) 0 = z col
  rcases le_total (z col) 0 with h | h
  · have hn : 0 ≤ -z col := neg_nonneg.mpr h
    rw [max_eq_right h, max_eq_left hn]
    ring
  · have hn : -z col ≤ 0 := neg_nonpos.mpr h
    rw [max_eq_left h, max_eq_right hn]
    ring

/-- Exact Lax LP for a fixed active KKT system. The objective vanishes. -/
def finiteKKTNonnegativeLP
    {V R : Type*} [DecidableEq V] [DecidableEq R]
    {r s : ℕ}
    (active : Finset R)
    (rows : FiniteKKTRow V R active ≃ Fin r)
    (vars : FiniteKKTSplitColumn V R active ≃ Fin s)
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ) : Program ℚ r s :=
  LaxFiniteLP.toLaxProgram rows vars
    (finiteKKTSplitMatrix Q A active)
    (finiteKKTRhs c b active) (fun _ => 0)

/-- Lax primal feasibility is equivalent to nonnegative split coordinates
plus precisely the original weak KKT inequalities. -/
theorem finiteKKTNonnegativeLP_feasible_iff
    {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    {r s : ℕ}
    (active : Finset R)
    (rows : FiniteKKTRow V R active ≃ Fin r)
    (vars : FiniteKKTSplitColumn V R active ≃ Fin s)
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ)
    (u : FiniteKKTSplitColumn V R active → ℚ) :
    PrimalFeasible
        (finiteKKTNonnegativeLP active rows vars Q c A b)
        (LaxFiniteLP.toFin vars u) ↔
      (∀ j, 0 ≤ u j) ∧
        FiniteKKTWeakSystem (RingHom.id ℚ) Q c A b active
          (finiteKKTUnsplitPoint active u) := by
  classical
  change PrimalFeasible
      (LaxFiniteLP.toLaxProgram rows vars
        (finiteKKTSplitMatrix Q A active)
        (finiteKKTRhs c b active) (fun _ => 0))
      (LaxFiniteLP.toFin vars u) ↔ _
  rw [LaxFiniteLP.feasible_iff]
  constructor
  · rintro ⟨hnonneg, hrows⟩
    refine ⟨hnonneg, ?_⟩
    intro row
    have h := hrows row
    rw [finiteKKTSplitMatrix_sum] at h
    simpa [FiniteKKTWeakSystem] using h
  · rintro ⟨hnonneg, hweak⟩
    refine ⟨hnonneg, ?_⟩
    intro row
    rw [finiteKKTSplitMatrix_sum]
    simpa [FiniteKKTWeakSystem] using hweak row

/-- An arbitrary feasible Lax vector decodes to the exact rational weak
KKT system, with no approximation or denominator premise. -/
theorem finiteKKTNonnegativeLP_decode
    {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    {r s : ℕ}
    (active : Finset R)
    (rows : FiniteKKTRow V R active ≃ Fin r)
    (vars : FiniteKKTSplitColumn V R active ≃ Fin s)
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ)
    (x : Fin s → ℚ)
    (hx : PrimalFeasible
      (finiteKKTNonnegativeLP active rows vars Q c A b) x) :
    FiniteKKTWeakSystem (RingHom.id ℚ) Q c A b active
      (finiteKKTUnsplitPoint active (LaxFiniteLP.fromFin vars x)) := by
  have h :=
    (finiteKKTNonnegativeLP_feasible_iff active rows vars Q c A b
      (LaxFiniteLP.fromFin vars x)).mp (by simpa using hx)
  exact h.2

/-- Conversely, every rational weak KKT point gives a feasible Lax point. -/
theorem finiteKKTNonnegativeLP_encode
    {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    {r s : ℕ}
    (active : Finset R)
    (rows : FiniteKKTRow V R active ≃ Fin r)
    (vars : FiniteKKTSplitColumn V R active ≃ Fin s)
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ)
    (z : FiniteKKTColumn V R active → ℚ)
    (hz : FiniteKKTWeakSystem (RingHom.id ℚ) Q c A b active z) :
    PrimalFeasible
      (finiteKKTNonnegativeLP active rows vars Q c A b)
      (LaxFiniteLP.toFin vars (finiteKKTSplitPoint active z)) := by
  apply (finiteKKTNonnegativeLP_feasible_iff active rows vars Q c A b
    (finiteKKTSplitPoint active z)).mpr
  refine ⟨finiteKKTSplitPoint_nonneg active z, ?_⟩
  simpa only [finiteKKTUnsplitPoint_split] using hz

/-- The objective of this feasibility LP is identically zero. -/
theorem finiteKKTNonnegativeLP_primalValue_zero
    {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    {r s : ℕ}
    (active : Finset R)
    (rows : FiniteKKTRow V R active ≃ Fin r)
    (vars : FiniteKKTSplitColumn V R active ≃ Fin s)
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ)
    (x : Fin s → ℚ) :
    primalValue (finiteKKTNonnegativeLP active rows vars Q c A b) x = 0 := by
  simp [primalValue, finiteKKTNonnegativeLP,
    LaxFiniteLP.toLaxProgram]

end FairDivision.FE
