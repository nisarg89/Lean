import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedMarket
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Explicit finite coding of the expanded hardness market

Mathlib's constructive `finProdFinEquiv` and `finSumFinEquiv` encode the
three named populations by integer intervals. This replaces the
choice-based cardinality equivalences used for the first mathematical
prototype. A full polynomial-time reduction still needs a cost model
for constructing values and recovering an HZ output.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Encode the three agent populations by concatenated finite ranges. -/
def expandedAgentRawCode (n k T : ℕ) :
    ExpandedAgent n k T ≃
      Fin ((n * k + n * k) + n * (2 * T - 1)) :=
  (Equiv.sumCongr
      (Equiv.sumCongr
        (finProdFinEquiv : Fin n × Fin k ≃ Fin (n * k))
        (finProdFinEquiv : Fin n × Fin k ≃ Fin (n * k)))
      (finProdFinEquiv :
        Fin n × Fin (2 * T - 1) ≃ Fin (n * (2 * T - 1)))).trans
    ((Equiv.sumCongr
        (finSumFinEquiv : Fin (n * k) ⊕ Fin (n * k) ≃
          Fin (n * k + n * k))
        (Equiv.refl (Fin (n * (2 * T - 1))))).trans finSumFinEquiv)

/-- Exact arithmetic converts the concatenated agent range to `A`. -/
def expandedAgentCode (n k T : ℕ) :
    ExpandedAgent n k T ≃ Fin (expandedAgentCount n k T) :=
  (expandedAgentRawCode n k T).trans
    (finCongr (by unfold expandedAgentCount interpolationCount; ring))

/-- Encode the three good populations by concatenated finite ranges. -/
def expandedGoodRawCode (n k T d : ℕ) :
    ExpandedGood n k T d ≃
      Fin ((n * k + universalGoodCount n k d) +
        zeroGoodCount n k T d) :=
  (Equiv.sumCongr
      (Equiv.sumCongr
        (finProdFinEquiv : Fin n × Fin k ≃ Fin (n * k))
        (Equiv.refl (Fin (universalGoodCount n k d))))
      (Equiv.refl (Fin (zeroGoodCount n k T d)))).trans
    ((Equiv.sumCongr
        (finSumFinEquiv :
          Fin (n * k) ⊕ Fin (universalGoodCount n k d) ≃
            Fin (n * k + universalGoodCount n k d))
        (Equiv.refl (Fin (zeroGoodCount n k T d)))).trans finSumFinEquiv)

/-- Exact arithmetic converts the concatenated good range to `A`. -/
def expandedGoodCode (n k T d : ℕ) :
    ExpandedGood n k T d ≃ Fin (expandedAgentCount n k T) :=
  (expandedGoodRawCode n k T d).trans
    (finCongr (by
      rw [← expandedGoodCount_eq_agentCount n k T d]
      unfold expandedGoodCount
      ring))

/-- The expanded square utility table with explicit finite-index coding. -/
noncomputable def expandedSquareValueExplicit {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i g : Fin (expandedAgentCount n k T)) : ℝ :=
  expandedValue u
    ((expandedAgentCode n k T).symm i)
    ((expandedGoodCode n k T d).symm g)

end FairDivision.FE.Hardness
