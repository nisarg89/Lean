import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceProjection
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessPriceCutoffRationalCore
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyRationalProjectionCore
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedPrices
import Mathlib.Tactic

/-!
# Rational formulas in the copied-allocation answer decoder

The mathematical FE recovery uses real-valued cutoff prices and a real
projection of the copied allocation. On rational solver data these are
ordinary rational operations and finite sums. The definitions here give
an executable rational syntax and show that its real interpretation is
exactly the manuscript's recovery data. The supporting dual and matching
correction must still be computed by separate finite algorithms.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The source-good price read from one fixed physical copy. -/
def expandedSourceCutoffPriceRat {n k T d : ℕ}
    (p : Fin (expandedAgentCount n k T) → ℚ)
    (ρ : ℚ) (c₀ : Fin k) (g : Fin n) : ℚ :=
  priceAfterCutoffRat p ρ
    (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c₀))))

/-- The rational source price casts to the real price used in the
mathematical recovery theorem. -/
theorem expandedSourceCutoffPriceRat_cast {n k T d : ℕ}
    (p : Fin (expandedAgentCount n k T) → ℚ)
    (ρ : ℚ) (c₀ : Fin k) (g : Fin n) :
    (expandedSourceCutoffPriceRat (d := d) p ρ c₀ g : ℝ) =
      expandedSourceCutoffPrice (d := d)
        (fun h => (p h : ℝ)) (ρ : ℝ) c₀ g := by
  exact priceAfterCutoffRat_cast p ρ _

/-- The exact projected mass of one original buyer-good pair. The two
finite sums are the copy buyers and the interpolation buyers in the
manuscript. -/
def expandedProjectedSourceMassRat {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) : ℚ :=
  (∑ c : Fin k,
    ((∑ a : Fin k,
      x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))) +
     (∑ t : Fin (2 * T - 1),
      x (expandedAgentCode n k T (Sum.inr (i, t)))
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))))) /
    (k : ℚ)

/-- Casting the rational projected mass gives the paper's real
projection exactly. -/
theorem expandedProjectedSourceMassRat_cast {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) :
    (expandedProjectedSourceMassRat (d := d) x i g : ℝ) =
      expandedProjectedSourceMass (d := d)
        (fun a h => (x a h : ℝ)) i g := by
  exact CopyProjection.projectedRat_cast
    (fun i a g c => x (expandedAgentCode n k T (.inl (.inl (i, a))))
      (expandedGoodCode n k T d (.inl (.inl (g, c)))))
    (fun i t g c => x (expandedAgentCode n k T (.inr (i, t)))
      (expandedGoodCode n k T d (.inl (.inl (g, c))))) i g

/-- Discard mass on a good the buyer does not approve when that good
has positive cutoff price. -/
def expandedRetainedSourceMassRat {n k T d : ℕ}
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) : ℚ :=
  if q g = 0 ∨ 0 < u i g then
    expandedProjectedSourceMassRat (d := d) x i g else 0

/-- The rational retention test agrees exactly with the real test
used in the FE recovery bounds. -/
theorem expandedRetainedSourceMassRat_cast {n k T d : ℕ}
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) :
    (expandedRetainedSourceMassRat (d := d) u q x i g : ℝ) =
      expandedRetainedSourceMass (d := d)
        (fun a h => (u a h : ℝ))
        (fun h => (q h : ℝ))
        (fun a h => (x a h : ℝ)) i g := by
  simpa only [CopyProjection.retainedRat, CopyProjection.retained,
    expandedRetainedSourceMassRat, expandedRetainedSourceMass,
    expandedProjectedSourceMassRat_cast] using
    CopyProjection.retainedRat_cast u q (expandedProjectedSourceMassRat (d := d) x) i g

end FairDivision.FE.Hardness
