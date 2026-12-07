import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalMarketCompletion
import Lax109476Proofs.RamUniformSolver
import Lax109476Proofs.CertificateSearch
import Mathlib.Tactic

/-!
# Exact rational LP for the source row-correction decoder

The real path argument supplies a feasible distance bound. This finite
rational LP asks for any doubly stochastic matrix on the same allowed
edges within that bound. Slack variables linearize entrywise absolute
distance. One call to the proved exact rational LP solver can then
produce the matrix without a separate physical path-search machine.
The runtime use of this LP is a recorded deviation from the manuscript's
path algorithm; the mathematical bound still comes from that algorithm.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open Lax109476.LinearProgram Lax109476.RationalCertificates

/-- One primal variable for each corrected entry and each distance
slack. -/
abbrev Variable (n : ℕ) :=
  (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- Four unit-mass inequalities per row/column, three local
inequalities per entry, and one total distance budget. -/
abbrev Constraint (n : ℕ) :=
  (Fin n × Fin 4) ⊕
    (((Fin n × Fin n) × Fin 3) ⊕ Unit)

/-- The coefficient of a corrected entry in one LP row. -/
def zCoefficient {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (r : Constraint n) (i g : Fin n) : ℚ :=
  match r with
  | .inl (k, t) =>
      if t.val = 0 then (if g = k then 1 else 0)
      else if t.val = 1 then (if g = k then -1 else 0)
      else if t.val = 2 then (if i = k then 1 else 0)
      else (if i = k then -1 else 0)
  | .inr (.inl ((a, b), t)) =>
      if i = a ∧ g = b then
        if t.val = 0 then (if allowed a b then 0 else 1)
        else if t.val = 1 then 1 else -1
      else 0
  | .inr (.inr _) => 0

/-- The coefficient of a distance slack in one LP row. -/
def slackCoefficient {n : ℕ}
    (r : Constraint n) (i g : Fin n) : ℚ :=
  match r with
  | .inl _ => 0
  | .inr (.inl ((a, b), t)) =>
      if i = a ∧ g = b ∧ t.val ≠ 0 then -1 else 0
  | .inr (.inr _) => 1

/-- The right side of each rational correction constraint. -/
def bound {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (r : Constraint n) : ℚ :=
  match r with
  | .inl (_, t) =>
      if t.val = 0 then 1
      else if t.val = 1 then -1
      else if t.val = 2 then 1 else -1
  | .inr (.inl ((i, g), t)) =>
      if t.val = 0 then 0
      else if t.val = 1 then Y i g else -Y i g
  | .inr (.inr _) => budget

/-- A single coefficient matrix over the structured finite row and
variable types. -/
def matrix {n : ℕ}
    (allowed : Fin n → Fin n → Bool) :
    Matrix (Constraint n) (Variable n) ℚ :=
  fun r v => match v with
    | .inl (i, g) => zCoefficient allowed r i g
    | .inr (i, g) => slackCoefficient r i g

/-- Explicit finite order of the correction's quota, entry, and
budget row banks. -/
def rowOrder (n : ℕ) :
    Constraint n ≃
      Fin (n * 4 + ((n * n) * 3 + 1)) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr
      ((Equiv.prodCongr finProdFinEquiv
        (Equiv.refl (Fin 3))).trans
          finProdFinEquiv)
      Lax109476Proofs.CertificateSearch.unitFin).trans
        finSumFinEquiv)).trans
          finSumFinEquiv

/-- Explicit row-major corrected entries followed by distance slacks. -/
def varOrder (n : ℕ) :
    Variable n ≃ Fin (n * n + n * n) :=
  (Equiv.sumCongr finProdFinEquiv
    finProdFinEquiv).trans finSumFinEquiv

def rowEquiv (n : ℕ) :
    Constraint n ≃ Fin (Fintype.card (Constraint n)) :=
  (rowOrder n).trans (finCongr (by simp [Constraint]))

def varEquiv (n : ℕ) :
    Variable n ≃ Fin (Fintype.card (Variable n)) :=
  (varOrder n).trans (finCongr (by simp [Variable]))

/-- Zero-objective feasibility LP. Its valid primal certificate is the
rational supported correction. -/
def program {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ) :
    Program ℚ (Fintype.card (Constraint n))
      (Fintype.card (Variable n)) where
  A r v := matrix allowed
    ((rowEquiv n).symm r) ((varEquiv n).symm v)
  b r := bound Y budget ((rowEquiv n).symm r)
  c _ := 0

/-- Read one corrected matrix entry from a solver primal vector. -/
def corrected {n : ℕ}
    (x : Fin (Fintype.card (Variable n)) → ℚ)
    (i g : Fin n) : ℚ :=
  x ((varEquiv n) (.inl (i, g)))

/-- Read one distance slack from the same vector. -/
def slack {n : ℕ}
    (x : Fin (Fintype.card (Variable n)) → ℚ)
    (i g : Fin n) : ℚ :=
  x ((varEquiv n) (.inr (i, g)))

end SupportCorrectionLP
end FairDivision.FE.Hardness
