import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPFiniteCoordinates
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPIntegerUpperRows
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Computable finite row numbering for the FE quadratic program

The order is the dual agent-item rectangle, then the seven displayed box
and positive-part row families. Mathlib's `finProdFinEquiv` and
`finSumFinEquiv` implement each rectangular and disjoint-sum segment.
-/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.FE

/-- The seven non-dual families in manuscript order. -/
abbrev SpernerQPBoundRowCode (n m : ℕ) :=
  Fin n ⊕ (Fin n ⊕ (Fin m ⊕ (Fin m ⊕ (Fin n ⊕ (Fin n ⊕ Fin n)))))

/-- The full row code, with the `n × m` dual rectangle first. -/
abbrev SpernerQPRowCode (n m : ℕ) :=
  (Fin n × Fin m) ⊕ SpernerQPBoundRowCode n m

/-- Computable constructor-level row encoding. -/
def spernerQPRowCodeEquiv (n m : ℕ) :
    SpernerQPRow n m ≃ SpernerQPRowCode n m where
  toFun
    | .dual i g => .inl (i, g)
    | .xiLower i => .inr (.inl i)
    | .xiUpper i => .inr (.inr (.inl i))
    | .priceLower g => .inr (.inr (.inr (.inl g)))
    | .priceUpper g => .inr (.inr (.inr (.inr (.inl g))))
    | .positiveLower i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .positiveUpper i => .inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))
    | .positiveAboveXi i => .inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))
  invFun
    | .inl (i, g) => .dual i g
    | .inr (.inl i) => .xiLower i
    | .inr (.inr (.inl i)) => .xiUpper i
    | .inr (.inr (.inr (.inl g))) => .priceLower g
    | .inr (.inr (.inr (.inr (.inl g)))) => .priceUpper g
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .positiveLower i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) => .positiveUpper i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => .positiveAboveXi i
  left_inv := by
    intro row
    cases row <;> rfl
  right_inv := by
    intro code
    rcases code with p | code
    · rcases p with ⟨i, g⟩
      rfl
    rcases code with i | code
    · rfl
    rcases code with i | code
    · rfl
    rcases code with g | code
    · rfl
    rcases code with g | code
    · rfl
    rcases code with i | code
    · rfl
    rcases code with i | i <;> rfl

private def spernerQPPositiveTailFinEquiv (n : ℕ) :
    (Fin n ⊕ (Fin n ⊕ Fin n)) ≃ Fin (n + (n + n)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

private def spernerQPPriceUpperTailFinEquiv (n m : ℕ) :
    (Fin m ⊕ (Fin n ⊕ (Fin n ⊕ Fin n))) ≃
      Fin (m + (n + (n + n))) :=
  (Equiv.sumCongr (Equiv.refl _) (spernerQPPositiveTailFinEquiv n)).trans
    finSumFinEquiv

private def spernerQPPriceLowerTailFinEquiv (n m : ℕ) :
    (Fin m ⊕ (Fin m ⊕ (Fin n ⊕ (Fin n ⊕ Fin n)))) ≃
      Fin (m + (m + (n + (n + n)))) :=
  (Equiv.sumCongr (Equiv.refl _) (spernerQPPriceUpperTailFinEquiv n m)).trans
    finSumFinEquiv

private def spernerQPXiUpperTailFinEquiv (n m : ℕ) :
    (Fin n ⊕ (Fin m ⊕ (Fin m ⊕ (Fin n ⊕ (Fin n ⊕ Fin n))))) ≃
      Fin (n + (m + (m + (n + (n + n))))) :=
  (Equiv.sumCongr (Equiv.refl _) (spernerQPPriceLowerTailFinEquiv n m)).trans
    finSumFinEquiv

private def spernerQPBoundFinEquiv (n m : ℕ) :
    SpernerQPBoundRowCode n m ≃
      Fin (n + (n + (m + (m + (n + (n + n)))))) :=
  (Equiv.sumCongr (Equiv.refl _) (spernerQPXiUpperTailFinEquiv n m)).trans
    finSumFinEquiv

/-- Number of FE QP inequalities: `n*m` dual rows and seven bound families. -/
def spernerQPRowCount (n m : ℕ) : ℕ := n * m + 5 * n + 2 * m

/-- Literal, computable numbering of the manuscript's inequalities. -/
def spernerQPRowFinEquiv (n m : ℕ) :
    SpernerQPRow n m ≃ Fin (spernerQPRowCount n m) :=
  ((spernerQPRowCodeEquiv n m).trans
    ((Equiv.sumCongr finProdFinEquiv (spernerQPBoundFinEquiv n m)).trans
      finSumFinEquiv)).trans
    (Equiv.cast (congrArg Fin (by
      omega : n * m + (n + (n + (m + (m + (n + (n + n)))))) =
        n * m + 5 * n + 2 * m)))

/-- Reindexing all FE QP inequalities is exact for any additive target. -/
theorem spernerQPRow_sum_fin {n m : ℕ} {K : Type*}
    [AddCommMonoid K] (f : SpernerQPRow n m → K) :
    (∑ row : SpernerQPRow n m, f row) =
      ∑ i : Fin (spernerQPRowCount n m),
        f ((spernerQPRowFinEquiv n m).symm i) := by
  exact Fintype.sum_equiv (spernerQPRowFinEquiv n m)
    f _ (by intro row; simp)

end FairDivision.FE
