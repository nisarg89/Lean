import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLaxProgram
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.RationalParetoSearchComplete
import Mathlib.Tactic

/-!
# Mathematical meaning of the concrete Lax Pareto LP

The optimal objective is positive exactly when a balanced fractional
Pareto improvement exists. This equivalence uses the manuscript's
already formalized rational/real transfer. Runtime of producing and
reading the LP words is kept separate.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram

/-- A positive-margin feasible point of the concrete LP is equivalent
to an actual failure of constrained fractional Pareto optimality. -/
theorem rationalParetoLax_positive_feasible_iff_not_fPO
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) :
    (∃ z : RationalParetoColumn n m → ℚ,
      PrimalFeasible (rationalParetoLaxProgram v A)
        (LaxFiniteLP.toFin (rationalParetoColumnCode n m) z) ∧
      0 < z (.inr ())) ↔
      ¬ IsConstrainedFPO
        (fun i g => (v i g : ℝ)) A := by
  constructor
  · rintro ⟨z, hz, hpos⟩ hfpo
    obtain ⟨hrows, hbox⟩ :=
      (rationalParetoLax_feasible_iff v A z).mp hz
    letI : LinearOrder (RationalParetoRow n m) :=
      finiteEncodingLinearOrder _
    letI : LinearOrder (RationalParetoColumn n m) :=
      finiteEncodingLinearOrder _
    obtain ⟨w, hw, _, _, _⟩ :=
      boxedFinitePositiveMarginSearch_complete
        (rationalParetoMatrix v) (rationalParetoRhs v A)
        rationalParetoLower rationalParetoUpper (.inr ()) rfl
        z hrows (by
          simpa [rationalParetoLower,
            rationalParetoUpper] using hbox) hpos
    have hsearch :
        rationalParetoImprovementSearch v A = some w := by
      simpa [rationalParetoImprovementSearch] using hw
    exact rationalParetoImprovementSearch_sound v A w
      hsearch hfpo
  · intro hnot
    obtain ⟨z, hz⟩ :=
      rationalParetoImprovementSearch_complete_of_not_fPO
        v A hnot
    obtain ⟨hrows, hbox, hpos⟩ :=
      rationalParetoImprovementSearch_rows v A z hz
    exact ⟨z, (rationalParetoLax_feasible_iff v A z).mpr
      ⟨hrows, hbox⟩, hpos⟩

end FairDivision.FE
