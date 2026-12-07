import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedRationalSourceColumns
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalSelectedFillPrice
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalBudgetCompletion
import Lax109476Proofs.RamUniformSolver
import Lax109476Proofs.CertificateSearch
import Mathlib.Tactic

/-!
# Exact rational LP for source-column completion

The manuscript proves existence of an allowed matching and uses it to
fill positive-price columns.  For the physical answer map, this zero-
objective LP finds any column completion with the same support, surplus,
and price bounds.  The matching and the manuscript's explicit fill remain
the feasibility witness; no matching algorithm is needed in the decoder.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open FairDivision.Finite
open RationalColumnFill
open RationalPathMove
open Lax109476.LinearProgram

/-- A completed entry and a row-surplus slack. -/
abbrev Variable (n : ℕ) :=
  (Fin n × Fin n) ⊕ Fin n

/-- Two column equalities, two entry restrictions, row-surplus and
price rows, and one total-surplus budget. -/
abbrev Constraint (n : ℕ) :=
  (((Fin n × Fin 2) ⊕ ((Fin n × Fin n) × Fin 2)) ⊕
    ((Fin n × Fin 2) ⊕ Unit))

/-- The selected positive-price column deficit. -/
def selectedDeficit {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) : ℚ :=
  ∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0),
    columnShortfallRat Y g

/-- The paper's total row-surplus budget after column filling. -/
def surplusBudget {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) : ℚ :=
  (∑ i : Fin n, rowSurplusRat Y i) + selectedDeficit Y q

/-- Coefficient of a completed allocation entry in one LP row. -/
def entryCoefficient {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (q : Fin n → ℚ)
    (r : Constraint n) (i g : Fin n) : ℚ :=
  match r with
  | .inl (.inl (h, sign)) =>
      if g = h then (if sign.val = 0 then 1 else -1) else 0
  | .inl (.inr ((a, b), kind)) =>
      if i = a ∧ g = b then
        if kind.val = 0 then -1
        else if allowed a b then 0 else 1
      else 0
  | .inr (.inl (a, kind)) =>
      if i = a then
        if kind.val = 0 then 1 else q g
      else 0
  | .inr (.inr _) => 0

/-- Coefficient of a nonnegative row-surplus slack. -/
def surplusCoefficient {n : ℕ}
    (r : Constraint n) (i : Fin n) : ℚ :=
  match r with
  | .inr (.inl (a, kind)) =>
      if a = i ∧ kind.val = 0 then -1 else 0
  | .inr (.inr _) => 1
  | .inl _ => 0

/-- Exact right side of each source-column LP row. -/
def bound {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (r : Constraint n) : ℚ :=
  match r with
  | .inl (.inl (_, sign)) =>
      if sign.val = 0 then 1 else -1
  | .inl (.inr ((i, g), kind)) =>
      if kind.val = 0 then -Y i g else 0
  | .inr (.inl (i, kind)) =>
      if kind.val = 0 then 1
      else (∑ g : Fin n, q g * Y i g) +
        M * selectedDeficit Y q
  | .inr (.inr _) => surplusBudget Y q

/-- Exact rational matrix over the structured row and variable types. -/
def matrix {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (q : Fin n → ℚ) :
    Matrix (Constraint n) (Variable n) ℚ :=
  fun r v => match v with
    | .inl (i, g) => entryCoefficient allowed q r i g
    | .inr i => surplusCoefficient r i

/-- Explicit physical order: column rows, entry rows, row budgets,
then total surplus. -/
def rowOrder (n : ℕ) :
    Constraint n ≃
      Fin ((n * 2 + (n * n) * 2) + (n * 2 + 1)) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr finProdFinEquiv
      ((Equiv.prodCongr finProdFinEquiv
        (Equiv.refl (Fin 2))).trans
          finProdFinEquiv)).trans
            finSumFinEquiv)
    ((Equiv.sumCongr finProdFinEquiv
      Lax109476Proofs.CertificateSearch.unitFin).trans
        finSumFinEquiv)).trans
          finSumFinEquiv

/-- Explicit row-major completed entries followed by surplus slacks. -/
def varOrder (n : ℕ) :
    Variable n ≃ Fin (n * n + n) :=
  (Equiv.sumCongr finProdFinEquiv
    (Equiv.refl (Fin n))).trans finSumFinEquiv

def rowEquiv (n : ℕ) :
    Constraint n ≃ Fin (Fintype.card (Constraint n)) :=
  (rowOrder n).trans (finCongr (by simp [Constraint]))

def varEquiv (n : ℕ) :
    Variable n ≃ Fin (Fintype.card (Variable n)) :=
  (varOrder n).trans (finCongr (by simp [Variable]))

/-- A zero-objective exact LP whose primal vector directly encodes
the desired rational column completion. -/
def program {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ) :
    Program ℚ (Fintype.card (Constraint n))
      (Fintype.card (Variable n)) where
  A r v := matrix allowed q
    ((rowEquiv n).symm r) ((varEquiv n).symm v)
  b r := bound Y q M ((rowEquiv n).symm r)
  c _ := 0

/-- Decode a completed rational matrix from a valid solver primal. -/
def completed {n : ℕ}
    (z : Fin (Fintype.card (Variable n)) → ℚ)
    (i g : Fin n) : ℚ :=
  z ((varEquiv n) (.inl (i, g)))

/-- Decode its row-surplus slack. -/
def surplus {n : ℕ}
    (z : Fin (Fintype.card (Variable n)) → ℚ)
    (i : Fin n) : ℚ :=
  z ((varEquiv n) (.inr i))

end SourceColumnLP
end FairDivision.FE.Hardness
