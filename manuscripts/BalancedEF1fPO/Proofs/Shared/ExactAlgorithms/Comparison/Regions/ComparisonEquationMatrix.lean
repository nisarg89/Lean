import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.RankMinorConverse
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Prod

/-!
# Pairwise tightness equations for the FE few-ties argument

The rows are the manuscript's item/agent-pair equations. The columns are
all welfare weights and every row potential except one anchored potential.
This module records the matrix uniformly over a coefficient ring, so the
same row selection can be used for independent indeterminates and for a
rational valuation table.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- An item and an ordered pair of distinct agents, with the smaller agent
listed first. -/
abbrev ComparisonEquationRow (n m : ℕ) :=
  Fin m × {ij : Fin n × Fin n // ij.1 < ij.2}

/-- All welfare-weight columns and all but one potential column. -/
abbrev ComparisonEquationColumn (n : ℕ) (anchor : Fin n) :=
  Fin n ⊕ {i : Fin n // i ≠ anchor}

/-- The manuscript's comparison matrix has `m * binom(n,2)` rows. -/
theorem card_comparisonEquationRow (n m : ℕ) :
    Fintype.card (ComparisonEquationRow n m) = m * n.choose 2 := by
  classical
  rw [Fintype.card_prod, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype]
  simpa [Finset.univ_product_univ] using
    (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n))))

/-- Anchoring one potential leaves `2n-1` columns. -/
theorem card_comparisonEquationColumn {n : ℕ} (anchor : Fin n) :
    Fintype.card (ComparisonEquationColumn n anchor) = 2 * n - 1 := by
  classical
  rw [Fintype.card_sum, Fintype.card_fin]
  have hcompl : Fintype.card {i : Fin n // i ≠ anchor} = n - 1 := by
    simpa using
      (Fintype.card_subtype_compl (fun i : Fin n => i = anchor))
  rw [hcompl]
  omega

/-- The matrix of pairwise equations
`αᵢ vᵢg - αⱼ vⱼg - ξᵢ + ξⱼ = 0`.
The potential at `anchor` is normalized to zero. -/
def comparisonEquationMatrix {n m : ℕ} {R : Type*} [CommRing R]
    (v : Fin n → Fin m → R) (anchor : Fin n) :
    Matrix (ComparisonEquationRow n m) (ComparisonEquationColumn n anchor) R :=
  fun row col =>
    let g := row.1
    let i := row.2.1.1
    let j := row.2.1.2
    match col with
    | Sum.inl a => (if a = i then v i g else 0) -
        (if a = j then v j g else 0)
    | Sum.inr a => (if a.1 = j then 1 else 0) -
        (if a.1 = i then 1 else 0)

/-- Applying a ring map to all valuation entries commutes with the
pairwise comparison matrix. -/
theorem comparisonEquationMatrix_map
    {n m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Fin n → Fin m → R) (anchor : Fin n) :
    (comparisonEquationMatrix v anchor).map f =
      comparisonEquationMatrix (fun i g => f (v i g)) anchor := by
  ext row col
  cases col <;> simp [comparisonEquationMatrix] <;> split_ifs <;> simp

/-- The independent-indeterminate comparison matrix. -/
noncomputable def genericComparisonEquationMatrix (n m : ℕ) (anchor : Fin n) :
    Matrix (ComparisonEquationRow n m) (ComparisonEquationColumn n anchor)
      (MvPolynomial (Fin n × Fin m) ℚ) :=
  comparisonEquationMatrix (fun i g => MvPolynomial.X (i, g)) anchor

/-- Rational evaluation of the generic matrix gives the concrete matrix. -/
theorem genericComparisonEquationMatrix_eval
    {n m : ℕ} (anchor : Fin n) (v : Fin n → Fin m → ℚ) :
    (genericComparisonEquationMatrix n m anchor).map
        (MvPolynomial.eval (fun ig : Fin n × Fin m => v ig.1 ig.2)) =
      comparisonEquationMatrix v anchor := by
  rw [genericComparisonEquationMatrix,
    comparisonEquationMatrix_map]
  congr 1
  funext i g
  simp

/-- Every minor specializes by evaluating its determinant polynomial. -/
theorem genericComparisonEquationMinor_eval
    {n m k : ℕ} (anchor : Fin n) (v : Fin n → Fin m → ℚ)
    (rows : Fin k → ComparisonEquationRow n m)
    (cols : Fin k → ComparisonEquationColumn n anchor) :
    MvPolynomial.eval (fun ig : Fin n × Fin m => v ig.1 ig.2)
      ((genericComparisonEquationMatrix n m anchor).submatrix rows cols).det =
      ((comparisonEquationMatrix v anchor).submatrix rows cols).det := by
  rw [RingHom.map_det]
  change (((genericComparisonEquationMatrix n m anchor).submatrix rows cols).map
      (MvPolynomial.eval (fun ig : Fin n × Fin m => v ig.1 ig.2))).det = _
  rw [← Matrix.submatrix_map]
  rw [genericComparisonEquationMatrix_eval]

end FairDivision.FE
