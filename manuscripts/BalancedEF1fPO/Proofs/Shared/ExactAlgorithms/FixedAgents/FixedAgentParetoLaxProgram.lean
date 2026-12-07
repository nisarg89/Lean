import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalParetoProgram
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.LaxFiniteLPAdapter
import Lax109476Proofs.CertificateSearch
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic

/-!
# Concrete finite-index LP for the FE Pareto acceptance test

The manuscript's exact fractional Pareto test has one positive gain
margin, boxed fractional coordinates, and lower-bound weak rows. The
imported Lax solver maximizes a linear objective over nonnegative
variables and upper-bound rows. These explicit sum/product encoders
avoid the noncomputable `Fintype.equivFin` adapter. A zero/positive
optimum decision still needs a costed encoder, solver call, and parser.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram

/-- Every original Pareto row plus one upper-box row per variable. -/
abbrev RationalParetoBoxRow (n m : ℕ) :=
  RationalParetoRow n m ⊕ RationalParetoColumn n m

/-- Direct row-major code of the original manuscript Pareto rows. -/
def rationalParetoRowCode (n m : ℕ) :
    RationalParetoRow n m ≃
      Fin (m * 2 + (n * 2 + (n + 1))) :=
  (Equiv.sumCongr
    ((Equiv.prodCongr (Equiv.refl (Fin m))
      finTwoEquiv.symm).trans finProdFinEquiv)
    ((Equiv.sumCongr
      ((Equiv.prodCongr (Equiv.refl (Fin n))
        finTwoEquiv.symm).trans finProdFinEquiv)
      ((Equiv.sumCongr (Equiv.refl (Fin n))
        Lax109476Proofs.CertificateSearch.unitFin).trans
          finSumFinEquiv)).trans finSumFinEquiv)).trans
      finSumFinEquiv

/-- Direct row-major code of the fractional coordinates and margin. -/
def rationalParetoColumnCode (n m : ℕ) :
    RationalParetoColumn n m ≃ Fin (n * m + 1) :=
  (Equiv.sumCongr finProdFinEquiv
    Lax109476Proofs.CertificateSearch.unitFin).trans
      finSumFinEquiv

/-- Explicit code of all Lax-form rows, including the upper box. -/
def rationalParetoBoxRowCode (n m : ℕ) :
    RationalParetoBoxRow n m ≃
      Fin ((m * 2 + (n * 2 + (n + 1))) + (n * m + 1)) :=
  (Equiv.sumCongr (rationalParetoRowCode n m)
    (rationalParetoColumnCode n m)).trans finSumFinEquiv

/-- The extra lower-bound rows `-x_j ≥ -1` encode `x_j ≤ 1`. -/
def rationalParetoBoxMatrix {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    RationalParetoBoxRow n m → RationalParetoColumn n m → ℚ
  | .inl row, col => rationalParetoMatrix v row col
  | .inr upper, col => if col = upper then -1 else 0

def rationalParetoBoxRhs {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    RationalParetoBoxRow n m → ℚ
  | .inl row => rationalParetoRhs v A row
  | .inr _ => -1

/-- Minimizing negative gain is maximizing the positive gain margin. -/
def rationalParetoNegMarginCost {n m : ℕ} :
    RationalParetoColumn n m → ℚ
  | .inl _ => 0
  | .inr () => -1

/-- The exact FE Pareto LP in the pinned rational solver's format. -/
def rationalParetoLaxProgram {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    Program ℚ
      ((m * 2 + (n * 2 + (n + 1))) + (n * m + 1))
      (n * m + 1) :=
  LaxFiniteLP.toLaxProgram
    (rationalParetoBoxRowCode n m)
    (rationalParetoColumnCode n m)
    (rationalParetoBoxMatrix v)
    (rationalParetoBoxRhs v A)
    rationalParetoNegMarginCost

/-- The added box row is exactly the upper bound on one variable. -/
theorem rationalParetoBoxRow_iff_upper {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (z : RationalParetoColumn n m → ℚ)
    (upper : RationalParetoColumn n m) :
    rationalParetoBoxRhs v A (.inr upper) ≤
      ∑ col : RationalParetoColumn n m,
        rationalParetoBoxMatrix v (.inr upper) col * z col ↔
      z upper ≤ 1 := by
  simp [rationalParetoBoxRhs, rationalParetoBoxMatrix,
    ite_mul, Fintype.sum_ite_eq']

/-- Feasible Lax points are precisely the manuscript's weak Pareto
rows together with the unit box; there are no hidden constraints. -/
theorem rationalParetoLax_feasible_iff {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (z : RationalParetoColumn n m → ℚ) :
    PrimalFeasible (rationalParetoLaxProgram v A)
      (LaxFiniteLP.toFin (rationalParetoColumnCode n m) z) ↔
      (∀ row : RationalParetoRow n m,
        rationalParetoRhs v A row ≤
          ∑ col : RationalParetoColumn n m,
            rationalParetoMatrix v row col * z col) ∧
      (∀ col : RationalParetoColumn n m,
        0 ≤ z col ∧ z col ≤ 1) := by
  rw [rationalParetoLaxProgram, LaxFiniteLP.feasible_iff]
  constructor
  · rintro ⟨hnonneg, hrows⟩
    refine ⟨(fun row => ?_), (fun col => ⟨hnonneg col, ?_⟩)⟩
    · simpa [rationalParetoBoxMatrix,
        rationalParetoBoxRhs] using hrows (.inl row)
    · exact (rationalParetoBoxRow_iff_upper v A z col).mp
        (hrows (.inr col))
  · rintro ⟨hrows, hbox⟩
    refine ⟨(fun col => (hbox col).1), ?_⟩
    intro row
    cases row with
    | inl original =>
        simpa [rationalParetoBoxMatrix,
          rationalParetoBoxRhs] using hrows original
    | inr upper =>
        exact (rationalParetoBoxRow_iff_upper v A z upper).mpr
          (hbox upper).2

/-- The solver objective is literally the gain margin. -/
theorem rationalParetoLax_primalValue_eq_margin {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (z : RationalParetoColumn n m → ℚ) :
    primalValue (rationalParetoLaxProgram v A)
      (LaxFiniteLP.toFin (rationalParetoColumnCode n m) z) =
        z (.inr ()) := by
  rw [rationalParetoLaxProgram,
    LaxFiniteLP.primalValue_toLaxProgram]
  simp [LaxFiniteLP.minValue,
    rationalParetoNegMarginCost, Fintype.sum_sum_type]

def rationalParetoLaxRows (n m : ℕ) : ℕ :=
  (m * 2 + (n * 2 + (n + 1))) + (n * m + 1)

def rationalParetoLaxColumns (n m : ℕ) : ℕ := n * m + 1

def rationalParetoLaxEntryCount (n m : ℕ) : ℕ :=
  rationalParetoLaxRows n m * rationalParetoLaxColumns n m +
    rationalParetoLaxRows n m + rationalParetoLaxColumns n m


end FairDivision.FE
