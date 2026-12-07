import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTNonnegativeLP
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPFiniteRows

/-!
# Computable fixed-size numbering for the padded FE KKT LP

The six row families have four copies of the literal QP inequalities
and two copies of the QP coordinates. Both split-variable copies have
the same primal-plus-row order. The equivalences are explicit finite-sum
encoders, with no active-set-dependent enumeration.

This file is
-/

set_option autoImplicit false

namespace FairDivision.FE

abbrev SpernerQPPaddedKKTRowCode (n m : ℕ) :=
  SpernerQPRow n m ⊕
    (SpernerQPRow n m ⊕
      (SpernerQPVar n m ⊕
        (SpernerQPVar n m ⊕
          (SpernerQPRow n m ⊕ SpernerQPRow n m))))

/-- Constructor-level ordering of the six padded weak-row families. -/
def spernerQPPaddedKKTRowCodeEquiv (n m : ℕ) :
    PaddedKKTRow (SpernerQPVar n m) (SpernerQPRow n m) ≃
      SpernerQPPaddedKKTRowCode n m where
  toFun
    | .primal row => .inl row
    | .multiplier row => .inr (.inl row)
    | .stationarityLower col => .inr (.inr (.inl col))
    | .stationarityUpper col => .inr (.inr (.inr (.inl col)))
    | .tightUpper row => .inr (.inr (.inr (.inr (.inl row))))
    | .inactiveZero row => .inr (.inr (.inr (.inr (.inr row))))
  invFun
    | .inl row => .primal row
    | .inr (.inl row) => .multiplier row
    | .inr (.inr (.inl col)) => .stationarityLower col
    | .inr (.inr (.inr (.inl col))) => .stationarityUpper col
    | .inr (.inr (.inr (.inr (.inl row)))) => .tightUpper row
    | .inr (.inr (.inr (.inr (.inr row)))) => .inactiveZero row
  left_inv := by
    intro row
    cases row <;> rfl
  right_inv := by
    intro code
    rcases code with row | code
    · rfl
    rcases code with row | code
    · rfl
    rcases code with col | code
    · rfl
    rcases code with col | code
    · rfl
    rcases code with row | row <;> rfl

/-- Literal count of fixed-size weak rows. -/
def spernerQPPaddedKKTRowCount (n m : ℕ) : ℕ :=
  4 * spernerQPRowCount n m + 2 * (n + (m + n))

/-- Literal count of nonnegative split coordinates. -/
def spernerQPPaddedKKTSplitCount (n m : ℕ) : ℕ :=
  2 * ((n + (m + n)) + spernerQPRowCount n m)

/-- Explicit row numbering; the mask affects coefficient values only. -/
def spernerQPPaddedKKTRowFinEquiv (n m : ℕ) :
    PaddedKKTRow (SpernerQPVar n m) (SpernerQPRow n m) ≃
      Fin (spernerQPPaddedKKTRowCount n m) := by
  let eR := spernerQPRowFinEquiv n m
  let eV := spernerQPVarFinEquiv n m
  let eRR := (Equiv.sumCongr eR eR).trans finSumFinEquiv
  let eVRR := (Equiv.sumCongr eV eRR).trans finSumFinEquiv
  let eVVRR := (Equiv.sumCongr eV eVRR).trans finSumFinEquiv
  let eRVVRR := (Equiv.sumCongr eR eVVRR).trans finSumFinEquiv
  let eRRVVRR := (Equiv.sumCongr eR eRVVRR).trans finSumFinEquiv
  exact (spernerQPPaddedKKTRowCodeEquiv n m).trans
    (eRRVVRR.trans (Equiv.cast (congrArg Fin (by
      dsimp [spernerQPPaddedKKTRowCount]
      omega))))

/-- Explicit split-variable numbering, independent of the active mask. -/
def spernerQPPaddedKKTSplitFinEquiv (n m : ℕ) :
    PaddedKKTSplitColumn (SpernerQPVar n m) (SpernerQPRow n m) ≃
      Fin (spernerQPPaddedKKTSplitCount n m) := by
  let eR := spernerQPRowFinEquiv n m
  let eV := spernerQPVarFinEquiv n m
  let eVR := (Equiv.sumCongr eV eR).trans finSumFinEquiv
  let eSplit := (Equiv.sumCongr eVR eVR).trans finSumFinEquiv
  exact eSplit.trans (Equiv.cast (congrArg Fin (by
    dsimp [spernerQPPaddedKKTSplitCount]
    omega)))

end FairDivision.FE
