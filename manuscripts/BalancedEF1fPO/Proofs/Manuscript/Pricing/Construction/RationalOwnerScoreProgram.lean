import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.RationalOwnerScoreDual
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Basis.WeakInequalityIndexedWitness

/-!
# Executable finite weak system for an optional compact fPO test

The owner-score certificate has only two agent-indexed coordinate families.
The input allocation determines a computable short/long row sign by bundle
cardinality. Constructive sum/product equivalences number every row and
coordinate for the shared exact rational weak-system scanner.

This file defines the program. Its mathematical soundness/completeness and
its bit-cost theorem are separate modules.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

abbrev OwnerScoreProgramRow (n m : ℕ) :=
  (Fin n) ⊕ ((Fin n × Fin m) ⊕ Fin n)

/-- A row has the floor quota exactly when its real extra mass is zero. The
Boolean comparison is computable from the integral allocation. -/
def ownerScoreShortRow {n m : ℕ} (A : Allocation n m)
    (i : Fin n) : Bool :=
  decide ((bundle A i).card = m / n)

/-- The fixed-agent linear system has one positive-weight row per agent, one
owner-score comparison per agent/item pair, and one complementary sign row
per agent. -/
def ownerScoreProgramCoeff {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    OwnerScoreProgramRow n m → (Fin n ⊕ Fin n) → ℚ
  | .inl i, col => ownerPositiveCoeff n i col
  | .inr (.inl (i, g)), col => ownerScoreCoeff v A (.inl (i, g)) col
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr i), .inr j =>
      if j = i then (if ownerScoreShortRow A i then -1 else 1) else 0

def ownerScoreProgramRhs {n m : ℕ} :
    OwnerScoreProgramRow n m → ℚ
  | .inl _ => 1
  | .inr _ => 0

private def ownerScoreProgramTailEquiv (n m : ℕ) :
    ((Fin n × Fin m) ⊕ Fin n) ≃ Fin (n * m + n) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin n))).trans
    finSumFinEquiv

/-- Constructive row numbering; the row count is `n+nm+n`. -/
def ownerScoreProgramRowEquiv (n m : ℕ) :
    Fin (n + (n * m + n)) ≃ OwnerScoreProgramRow n m :=
  ((Equiv.sumCongr (Equiv.refl (Fin n))
      (ownerScoreProgramTailEquiv n m)).trans finSumFinEquiv).symm

/-- Constructive coordinate numbering; there are exactly `2n` unknowns. -/
def ownerScoreProgramColumnEquiv (n : ℕ) :
    Fin (n + n) ≃ (Fin n ⊕ Fin n) :=
  finSumFinEquiv.symm

/-- Fin-indexed rational matrix consumed by the exact weak-system scanner. -/
def ownerScoreProgramMatrix {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    Matrix (Fin (n + (n * m + n))) (Fin (n + n)) ℚ :=
  fun row col => ownerScoreProgramCoeff v A
    (ownerScoreProgramRowEquiv n m row)
    (ownerScoreProgramColumnEquiv n col)

/-- Fin-indexed right-hand side for the normalized positive-weight system. -/
def ownerScoreProgramVector {n m : ℕ} :
    Fin (n + (n * m + n)) → ℚ :=
  fun row => ownerScoreProgramRhs (ownerScoreProgramRowEquiv n m row)

/-- Exact rational search for positive weights and row potentials satisfying
all owner-score comparisons. `some` carries the vector of `2n` coordinates. -/
def ownerScoreProgramSearch {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    Option ((Fin n ⊕ Fin n) → ℚ) :=
  weakIndexedWitnessSearch
    (ownerScoreProgramRowEquiv n m)
    (ownerScoreProgramColumnEquiv n)
    (ownerScoreProgramCoeff v A)
    (ownerScoreProgramRhs (n := n) (m := m))

end FairDivision.FE
