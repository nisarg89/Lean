import ArithmeticPrograms.Machines.TM2HeterogeneousComposition

/-!
# Compatibility names for the shared heterogeneous TM2 composition proof

The actual certificate is shared in `Optimization/TM2HeterogeneousComposition`.
Section 3 clocks, Section 4 hardness, and Section 5 output writers reuse it.
No proof is duplicated by this compatibility module.
-/

namespace FairDivision.FE.Hardness.TM2HeterogeneousComposition

export FairDivision.Optimization.TM2HeterogeneousComposition
  (compose comp composeFinite finite_comp)

end FairDivision.FE.Hardness.TM2HeterogeneousComposition
