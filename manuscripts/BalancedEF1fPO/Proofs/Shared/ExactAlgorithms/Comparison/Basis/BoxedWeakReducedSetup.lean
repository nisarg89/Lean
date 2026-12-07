import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.BoxedWeakBasisSearch
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.WeakSlackReducedCramer

/-!
# Small selected systems for the boxed margin LP

The boxed LP has `r + c` rows, `c` shifted-variable columns, and one
slack column for each row. Negating each upper-bound row changes its
positive identity slack to the negative identity convention used by
`selectedWeakSlackMatrix`. This is an exact row operation. A full
selected basis therefore leaves a square system on only its selected
shifted-variable columns, of order at most `c`.

This file records the computable index split and row-sign transform.
The reduced Cramer candidate and objective-preserving scan are separate
follow-up modules. No runtime claim is made here.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Original-variable block of the boxed LP after negating upper rows. -/
def boxedReducedVariableMatrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) :
    Matrix (Fin r ⊕ Fin c) (Fin c) ℚ
  | .inl i, j => A i j
  | .inr i, j => if i = j then -1 else 0

/-- Row multiplier converting the boxed slack block to a uniform `-I`. -/
def boxedRowMultiplier {r c : ℕ} : Fin r ⊕ Fin c → ℚ
  | .inl _ => 1
  | .inr _ => -1

/-- The boxed matrix, with every upper-bound row negated and both row and
column indices written as structured sums. -/
def boxedNegativeSlackMatrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) :
    Matrix (Fin r ⊕ Fin c) (Fin c ⊕ (Fin r ⊕ Fin c)) ℚ
  | row, .inl j => boxedReducedVariableMatrix A row j
  | row, .inr slack => if row = slack then -1 else 0

/-- Negating the upper rows turns the boxed matrix into a uniform signed
identity slack system. This identity is the algebraic bridge to the
compiled `WeakSlackReducedBasis` results. -/
theorem boxedNegativeSlackMatrix_eq_rowScaled {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (row : Fin r ⊕ Fin c) (col : Fin c ⊕ (Fin r ⊕ Fin c)) :
    boxedNegativeSlackMatrix A row col =
      boxedRowMultiplier row *
        boxedWeakSlackMatrix A row col := by
  cases row with
  | inl i =>
      rcases col with j | k | k <;>
        simp [boxedNegativeSlackMatrix, boxedReducedVariableMatrix,
          boxedRowMultiplier, boxedWeakSlackMatrix]
  | inr i =>
      rcases col with j | k | k <;>
        simp [boxedNegativeSlackMatrix, boxedReducedVariableMatrix,
          boxedRowMultiplier, boxedWeakSlackMatrix]

/-- Selected shifted-variable columns of a Fin-numbered full basis. -/
def boxedBasisVariableColumns {r c : ℕ}
    (S : Finset (Fin (c + (r + c)))) : Finset (Fin c) :=
  Finset.univ.filter fun j =>
    (boxedWeakColumnFinEquiv r c).symm (.inl j) ∈ S

/-- Selected slack columns, identified by their corresponding rows. -/
def boxedBasisSlackRows {r c : ℕ}
    (S : Finset (Fin (c + (r + c)))) : Finset (Fin r ⊕ Fin c) :=
  Finset.univ.filter fun row =>
    (boxedWeakColumnFinEquiv r c).symm (.inr row) ∈ S

/-- Every selected boxed basis splits into selected shifted-variable and
selected slack columns. -/
def boxedBasisSplitEquiv {r c : ℕ}
    (S : Finset (Fin (c + (r + c)))) :
    S ≃ boxedBasisVariableColumns S ⊕ boxedBasisSlackRows S := by
  let e := boxedWeakColumnFinEquiv r c
  let q : (Fin c ⊕ (Fin r ⊕ Fin c)) → Prop :=
    fun x => e.symm x ∈ S
  let eS : S ≃ {x // q x} :=
    e.subtypeEquiv (by intro j; simp [q, e])
  let eV : {j : Fin c // q (.inl j)} ≃ boxedBasisVariableColumns S :=
    Equiv.subtypeEquivRight (by intro j; simp [q, boxedBasisVariableColumns, e])
  let eL : {row : Fin r ⊕ Fin c // q (.inr row)} ≃
      boxedBasisSlackRows S :=
    Equiv.subtypeEquivRight (by intro row; simp [q, boxedBasisSlackRows, e])
  exact (eS.trans Equiv.subtypeSum).trans (Equiv.sumCongr eV eL)

/-- A row-size selected basis leaves equally many shifted-variable
columns and omitted slack rows. -/
theorem boxedBasis_reduced_card {r c : ℕ}
    (S : Finset (Fin (c + (r + c)))) (hcard : S.card = r + c) :
    (boxedBasisVariableColumns S).card =
      (omittedWeakSlackRows (boxedBasisSlackRows S)).card := by
  classical
  have hsplit : S.card = (boxedBasisVariableColumns S).card +
      (boxedBasisSlackRows S).card := by
    simpa using Fintype.card_congr (boxedBasisSplitEquiv S)
  have hsum : (boxedBasisVariableColumns S).card +
      (boxedBasisSlackRows S).card = r + c := by omega
  have hcard' : Fintype.card (boxedBasisVariableColumns S) +
      (boxedBasisSlackRows S).card = Fintype.card (Fin r ⊕ Fin c) := by
    simpa only [Fintype.card_coe, Fintype.card_sum, Fintype.card_fin] using hsum
  simpa only [Fintype.card_coe] using
    (reducedWeakSlack_card (V := boxedBasisVariableColumns S)
      (L := boxedBasisSlackRows S) hcard')

/-- Increasing-order matching for the small Cramer square. -/
def boxedBasisReducedOrderEquiv {r c : ℕ}
    (S : Finset (Fin (c + (r + c)))) (hcard : S.card = r + c) :
    boxedBasisVariableColumns S ≃
      omittedWeakSlackRows (boxedBasisSlackRows S) := by
  letI : LinearOrder (Fin r ⊕ Fin c) :=
    LinearOrder.lift' (finSumFinEquiv : Fin r ⊕ Fin c ≃ Fin (r + c))
      (finSumFinEquiv : Fin r ⊕ Fin c ≃ Fin (r + c)).injective
  exact ((boxedBasisVariableColumns S).orderIsoOfFin rfl).toEquiv.symm.trans
    ((omittedWeakSlackRows (boxedBasisSlackRows S)).orderIsoOfFin
      (boxedBasis_reduced_card S hcard).symm).toEquiv

/-- The small Cramer square has order at most the original coordinate
count, independent of all comparison rows. -/
theorem boxedBasisVariableColumns_card_le {r c : ℕ}
    (S : Finset (Fin (c + (r + c)))) :
    (boxedBasisVariableColumns S).card ≤ c := by
  simpa using Finset.card_le_card
    (Finset.subset_univ (boxedBasisVariableColumns S))

/-- Selected original columns after the upper-row sign change. -/
def boxedSelectedVariableMatrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (V : Finset (Fin c)) : Matrix (Fin r ⊕ Fin c) V ℚ :=
  (boxedReducedVariableMatrix A).submatrix id Subtype.val

/-- The small selected square. Its order is at most `c` regardless of
how many comparison rows the prefix oracle has. -/
def boxedReducedSquare {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin (c + (r + c)))) (hcard : S.card = r + c) :
    Matrix (boxedBasisVariableColumns S) (boxedBasisVariableColumns S) ℚ :=
  (reducedWeakSlackMatrix
    (boxedSelectedVariableMatrix A (boxedBasisVariableColumns S))
    (boxedBasisSlackRows S)).submatrix
      (boxedBasisReducedOrderEquiv S hcard) id

end FairDivision.FE
