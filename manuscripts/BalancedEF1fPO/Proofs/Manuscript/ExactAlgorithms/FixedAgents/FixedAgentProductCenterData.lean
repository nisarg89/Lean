import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductIntegerTable

/-!
# The product-scaled integer center

This data declaration is shared by the numeric-width lemmas and the
ordinary preprocessor. It is moved unchanged from
`FixedAgentFullOrdinaryPreprocessor`, which imports this module.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The flat integer center that the product-scaling machine computes. -/
def fixedAgentProductCenter {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : Fin (n * m) → ℚ :=
  fun t =>
    let p : Fin n × Fin m := finProdFinEquiv.symm t
    (fixedAgentProductIntegerValues v p.1 p.2 : ℚ)

end FairDivision.FE
