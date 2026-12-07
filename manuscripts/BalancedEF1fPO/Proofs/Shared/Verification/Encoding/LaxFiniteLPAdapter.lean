import Lax109476Proofs.Optimization
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Finite-index rational minimization in Lax's LP format

The manuscript uses minimization with rows b_i ≤ Σ_j A_ij x_j and x ≥ 0.
The verified Lax solver maximizes c·x under A x ≤ b and x ≥ 0.
Explicit row and variable equivalences turn the former program into the
latter by negating every row and the objective.

The equivalences are data, not a runtime theorem. Choosing them generically
via Fintype.equivFin is noncomputable. FE's concrete row and edge types need
explicit computable encoders, input-size bounds, and output decoding before
the Lax solver's polynomial runtime can be transported to FE.
-/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.FE.LaxFiniteLP

open Lax109476.LinearProgram

/-- A rational minimization point with nonnegative variables and lower-bound rows. -/
def MinFeasible {I J : Type*} [Fintype J] [DecidableEq J]
    (A : I → J → ℚ) (b : I → ℚ) (x : J → ℚ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ ∑ j : J, A i j * x j

/-- The objective minimized in the original finite-index program. -/
def minValue {J : Type*} [Fintype J] [DecidableEq J]
    (c x : J → ℚ) : ℚ :=
  ∑ j : J, c j * x j

/-- Reindex a finite variable vector using an explicitly supplied equivalence. -/
def toFin {J : Type*} {n : ℕ} (e : J ≃ Fin n)
    (x : J → ℚ) : Fin n → ℚ := fun k => x (e.symm k)

/-- Restore the original variable indices from their finite encoding. -/
def fromFin {J : Type*} {n : ℕ} (e : J ≃ Fin n)
    (x : Fin n → ℚ) : J → ℚ := fun j => x (e j)

@[simp] theorem fromFin_toFin {J : Type*} {n : ℕ}
    (e : J ≃ Fin n) (x : J → ℚ) : fromFin e (toFin e x) = x := by
  funext j
  simp [fromFin, toFin]

@[simp] theorem toFin_fromFin {J : Type*} {n : ℕ}
    (e : J ≃ Fin n) (x : Fin n → ℚ) : toFin e (fromFin e x) = x := by
  funext k
  simp [fromFin, toFin]

/-- Negate a finite-index minimization program into Lax's maximization form. -/
def toLaxProgram {I J : Type*} {m n : ℕ}
    (rows : I ≃ Fin m) (vars : J ≃ Fin n)
    (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ) :
    Program ℚ m n where
  A i j := -A (rows.symm i) (vars.symm j)
  b i := -b (rows.symm i)
  c j := -c (vars.symm j)

/-- Each encoded row is the negative of the manuscript's row sum. -/
theorem rowValue_toLaxProgram {I J : Type*} {m n : ℕ}
    [Fintype J] [DecidableEq J]
    (rows : I ≃ Fin m) (vars : J ≃ Fin n)
    (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ)
    (x : J → ℚ) (i : Fin m) :
    rowValue (toLaxProgram rows vars A b c) (toFin vars x) i =
      -(∑ j : J, A (rows.symm i) j * x j) := by
  calc
    _ = ∑ k : Fin n, -(A (rows.symm i) (vars.symm k) *
          x (vars.symm k)) := by
      simp [rowValue, toLaxProgram, toFin, neg_mul]
    _ = -(∑ k : Fin n, A (rows.symm i) (vars.symm k) *
          x (vars.symm k)) := by
      rw [Finset.sum_neg_distrib]
    _ = -(∑ j : J, A (rows.symm i) j * x j) := by
      congr 1
      exact vars.symm.sum_comp (fun j => A (rows.symm i) j * x j)

/-- The maximized Lax objective is exactly the negative minimized objective. -/
theorem primalValue_toLaxProgram {I J : Type*} {m n : ℕ}
    [Fintype J] [DecidableEq J]
    (rows : I ≃ Fin m) (vars : J ≃ Fin n)
    (A : I → J → ℚ) (b : I → ℚ) (c x : J → ℚ) :
    primalValue (toLaxProgram rows vars A b c) (toFin vars x) =
      -minValue c x := by
  calc
    _ = ∑ k : Fin n, -(c (vars.symm k) * x (vars.symm k)) := by
      simp [primalValue, toLaxProgram, toFin, neg_mul]
    _ = -(∑ k : Fin n, c (vars.symm k) * x (vars.symm k)) := by
      rw [Finset.sum_neg_distrib]
    _ = -minValue c x := by
      change -(∑ k : Fin n, c (vars.symm k) * x (vars.symm k)) =
        -(∑ j : J, c j * x j)
      congr 1
      exact vars.symm.sum_comp (fun j => c j * x j)

/-- Exact equivalence of original and encoded primal feasibility. -/
theorem feasible_iff {I J : Type*} {m n : ℕ}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (rows : I ≃ Fin m) (vars : J ≃ Fin n)
    (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ)
    (x : J → ℚ) :
    PrimalFeasible (toLaxProgram rows vars A b c) (toFin vars x) ↔
      MinFeasible A b x := by
  constructor
  · intro hx
    constructor
    · intro j
      simpa [toFin] using hx.1 (vars j)
    · intro i
      have hi := hx.2 (rows i)
      rw [rowValue_toLaxProgram] at hi
      have hnorm : -(∑ j : J, A i j * x j) ≤ -b i := by
        simpa [toLaxProgram] using hi
      exact neg_le_neg_iff.mp hnorm
  · intro hx
    constructor
    · intro k
      exact hx.1 (vars.symm k)
    · intro i
      rw [rowValue_toLaxProgram]
      change -(∑ j : J, A (rows.symm i) j * x j) ≤ -b (rows.symm i)
      exact neg_le_neg (hx.2 (rows.symm i))

/-- The same feasibility equivalence for an arbitrary Lax-form vector. -/
theorem feasible_iff_fromFin {I J : Type*} {m n : ℕ}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (rows : I ≃ Fin m) (vars : J ≃ Fin n)
    (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ)
    (x : Fin n → ℚ) :
    PrimalFeasible (toLaxProgram rows vars A b c) x ↔
      MinFeasible A b (fromFin vars x) := by
  simpa using feasible_iff rows vars A b c (fromFin vars x)

/-- The same objective identity for an arbitrary Lax-form vector. -/
theorem primalValue_eq_neg_minValue_fromFin {I J : Type*} {m n : ℕ}
    [Fintype J] [DecidableEq J]
    (rows : I ≃ Fin m) (vars : J ≃ Fin n)
    (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ)
    (x : Fin n → ℚ) :
    primalValue (toLaxProgram rows vars A b c) x =
      -minValue c (fromFin vars x) := by
  simpa using primalValue_toLaxProgram rows vars A b c (fromFin vars x)

/-- An original minimizer: a feasible point of least rational cost. -/
def MinOptimal {I J : Type*} [Fintype J] [DecidableEq J]
    (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ)
    (x : J → ℚ) : Prop :=
  MinFeasible A b x ∧
    ∀ y : J → ℚ, MinFeasible A b y → minValue c x ≤ minValue c y

/-- Minimizers become Lax maximizers, and conversely. -/
theorem optimal_iff {I J : Type*} {m n : ℕ}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (rows : I ≃ Fin m) (vars : J ≃ Fin n)
    (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ)
    (x : J → ℚ) :
    IsPrimalOptimal (toLaxProgram rows vars A b c) (toFin vars x) ↔
      MinOptimal A b c x := by
  constructor
  · rintro ⟨hx, hopt⟩
    refine ⟨(feasible_iff rows vars A b c x).mp hx, ?_⟩
    intro y hy
    have hyLax := (feasible_iff rows vars A b c y).mpr hy
    have h := hopt (toFin vars y) hyLax
    rw [primalValue_toLaxProgram, primalValue_toLaxProgram] at h
    exact neg_le_neg_iff.mp h
  · rintro ⟨hx, hopt⟩
    refine ⟨(feasible_iff rows vars A b c x).mpr hx, ?_⟩
    intro z hz
    have hy := (feasible_iff_fromFin rows vars A b c z).mp hz
    have h := hopt (fromFin vars z) hy
    rw [primalValue_eq_neg_minValue_fromFin, primalValue_toLaxProgram]
    exact neg_le_neg h

/-- Convenient mathematical reindexing for arbitrary finite types.
This definition is noncomputable and carries no algorithmic runtime claim. -/
noncomputable def arbitraryFiniteProgram {I J : Type*}
    [Fintype I] [Fintype J]
    (A : I → J → ℚ) (b : I → ℚ) (c : J → ℚ) :
    Program ℚ (Fintype.card I) (Fintype.card J) :=
  toLaxProgram (Fintype.equivFin I) (Fintype.equivFin J) A b c

end FairDivision.FE.LaxFiniteLP
