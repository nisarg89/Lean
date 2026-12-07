import BalancedEF1fPO.Proofs.Manuscript.Verification.Kuhn.SpernerLemmas.SpernerKuhnFiniteWitnessLabel
import FairDivision.Computation.Optimization.Convexity.ParametricSimplexDual

/-!
# A mathematical FE top label from the selected regularized dual

The existence proof already provides a continuous selected regularized dual
and a balanced score maximizer at every weight. These mathematical choices
supply the price and allocation inputs to the finite H/K boundary-label
bridge, hence one proper top Kuhn coloring. The theorem records the chosen
dual and allocation functions so later work can identify the exact rational
QP, integral flow, and witness region used by the computational paper.

This theorem is mathematical existence. It does not certify polynomial-time
selection, rational output, or an FP label circuit.

-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN
open FairDivision.Optimization

/-- A selected regularized dual and balanced score maximizers determine a
proper top Kuhn coloring under the manuscript's finite H/K margin. -/
theorem exists_kuhnFiniteTopColoring_of_selectedDual {d q m : ℕ}
    (hq : 0 < q) (hm : d + 1 ≤ m)
    (v : Fin (d + 1) → Fin m → ℝ)
    (V ρ γ ε δ lam : ℝ)
    (hV : 0 ≤ V) (hitem : ∀ a g, |v a g| ≤ V)
    (hρ : 0 < ρ) (hγ : 0 ≤ γ)
    (hρUpper : ((d + 1 : ℕ) : ℝ) * ρ < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hlam : 0 < lam)
    (hmargin :
      (((d + 1 - 1 : ℕ) : ℝ) *
          (ε * pricePrefixBound (d + 1) m (dualBoxRadiusAt V) +
            ρ * (2 * (((m / (d + 1) : ℕ) : ℝ) + 1) * V)) + 4 * δ) <
        γ * (1 / (((d + 1 : ℕ) : ℝ)) - ρ) -
          ρ * (2 * (((m / (d + 1) : ℕ) : ℝ) + 2) * V)) :
    ∃ z : stdSimplex ℝ (Fin (d + 1)) → DualPoint (d + 1) m,
      ∃ A : Pt d q → BalancedAllocation (d + 1) m,
        ∃ C : SpernerColoring d q,
          Continuous z ∧
          (∀ w, z w ∈ dualFeasibleBox v (simplexWeights ρ w)
              (dualBoxRadiusAt V) ∧
            ∀ u ∈ dualFeasibleBox v (simplexWeights ρ w)
                (dualBoxRadiusAt V),
              regularizedDualObjective lam (z w) ≤
                regularizedDualObjective lam u) ∧
          (∀ t, IsScoreMax v
            (simplexWeights ρ (kuhnFiniteGridWeight hq t))
            (z (kuhnFiniteGridWeight hq t)).2 ε (A t).1) ∧
          (∀ t, C.color t =
            finiteShiftedLabel (Nat.succ_pos d) hm v ρ γ δ
              (kuhnFiniteGridWeight hq t) (A t)) := by
  classical
  obtain ⟨z, hzcont, hz⟩ := exists_continuous_simplex_dual_item_bound
    (Nat.succ_pos d) v V hV hitem ρ lam hρ hρUpper hlam
  have hA : ∀ t : Pt d q,
      ∃ A : BalancedAllocation (d + 1) m,
        IsScoreMax v
          (simplexWeights ρ (kuhnFiniteGridWeight hq t))
          (z (kuhnFiniteGridWeight hq t)).2 ε A.1 := by
    intro t
    obtain ⟨B, hB⟩ := exists_balancedScore_max (Nat.succ_pos d) v
      (simplexWeights ρ (kuhnFiniteGridWeight hq t))
      (z (kuhnFiniteGridWeight hq t)).2 ε
    exact ⟨⟨B, hB.1⟩, hB⟩
  choose A hscore using hA
  have hM : 0 ≤ dualBoxRadiusAt V := by
    unfold dualBoxRadiusAt
    linarith
  have hp : ∀ t : Pt d q, ∀ g : Fin m,
      |(z (kuhnFiniteGridWeight hq t)).2 g| ≤ dualBoxRadiusAt V := by
    intro t g
    exact (hz (kuhnFiniteGridWeight hq t)).1.2.1 g
  let C : SpernerColoring d q :=
    kuhnTopColoringOfFiniteWitness hq hm v V ρ γ ε δ
      (dualBoxRadiusAt V) hV hitem (le_of_lt hρ) hγ hρUpper
      hε hδ hM
      (fun t => (z (kuhnFiniteGridWeight hq t)).2) hp
      A hscore hmargin
  refine ⟨z, A, C, hzcont, hz, hscore, ?_⟩
  intro t
  rfl

end FairDivision.FE
