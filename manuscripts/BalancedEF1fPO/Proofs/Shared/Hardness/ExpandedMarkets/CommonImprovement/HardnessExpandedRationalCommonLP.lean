import FairDivision.Markets.HyllandZeckhauser.Support.HardnessCommonDualNormalized
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalRecoveryFormulas
import Lax109476Proofs.RamUniformSolver
import Mathlib.Tactic

/-!
# Exact rational LP for the expanded common-improvement dual

The copied allocation and square values are rational. This is the
paper's common-gain submatching LP in the exact maximization format of
the proved rational LP solver. Its optimal dual vector supplies rational
welfare weights, row potentials, and prices before the manuscript's
minimal-price normalization.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax109476.LinearProgram

/-- Rational agent-row, good-column, and common-gain inequalities. -/
def coefficient {A : ℕ}
    (w : Fin A → Fin A → ℚ) :
    CommonLPRow A → CommonLPVar A → ℚ
  | .inl (.inl i), .inl (j, _) => if i = j then 1 else 0
  | .inl (.inr g), .inl (_, h) => if g = h then 1 else 0
  | .inr i, .inl (j, g) => if i = j then -w i g else 0
  | .inr _, .inr true => 1
  | .inr _, .inr false => -1
  | .inl _, .inr _ => 0

/-- The rational baseline utility of an incumbent buyer. -/
def ownUtility {A : ℕ}
    (w x : Fin A → Fin A → ℚ) (i : Fin A) : ℚ :=
  ∑ g : Fin A, w i g * x i g

/-- The upper bounds corresponding to the paper's `A z ≥ b` rows. -/
def bound {A : ℕ}
    (w x : Fin A → Fin A → ℚ) :
    CommonLPRow A → ℚ
  | .inl _ => 1
  | .inr i => -ownUtility w x i

/-- Maximize the positive minus negative common-gain variables. -/
def objective {A : ℕ} : CommonLPVar A → ℚ
  | .inl _ => 0
  | .inr true => 1
  | .inr false => -1

/-- Explicit left-to-right finite order of the three LP row banks. -/
def rowOrder (A : ℕ) :
    CommonLPRow A ≃ Fin ((A + A) + A) :=
  (Equiv.sumCongr finSumFinEquiv
    (Equiv.refl (Fin A))).trans finSumFinEquiv

/-- Explicit row-major allocation variables followed by two gain
variables. -/
def varOrder (A : ℕ) :
    CommonLPVar A ≃ Fin (A * A + 2) :=
  (Equiv.sumCongr finProdFinEquiv
    finTwoEquiv.symm).trans finSumFinEquiv

/-- The solver index uses the explicit row-bank order. -/
def rowEquiv (A : ℕ) :
    CommonLPRow A ≃ Fin (Fintype.card (CommonLPRow A)) :=
  (rowOrder A).trans (finCongr (by simp [CommonLPRow]))

/-- The solver index uses the explicit variable-bank order. -/
def varEquiv (A : ℕ) :
    CommonLPVar A ≃ Fin (Fintype.card (CommonLPVar A)) :=
  (varOrder A).trans (finCongr (by simp [CommonLPVar]))

/-- The exact rational common-gain program handed to Lax's solver. -/
def program {A : ℕ}
    (w x : Fin A → Fin A → ℚ) :
    Program ℚ (Fintype.card (CommonLPRow A))
      (Fintype.card (CommonLPVar A)) where
  A r v := coefficient w
    ((rowEquiv A).symm r) ((varEquiv A).symm v)
  b r := bound w x ((rowEquiv A).symm r)
  c v := objective ((varEquiv A).symm v)

/-- Read the rational common-dual multipliers from an optimal LP
certificate. -/
def weight {A : ℕ}
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ)
    (i : Fin A) : ℚ :=
  dual ((rowEquiv A) (.inr i))

def potential {A : ℕ}
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ)
    (i : Fin A) : ℚ :=
  dual ((rowEquiv A) (.inl (.inl i)))

def price {A : ℕ}
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ)
    (g : Fin A) : ℚ :=
  dual ((rowEquiv A) (.inl (.inr g)))

end RationalCommonLP
end FairDivision.FE.Hardness
