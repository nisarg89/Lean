import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentValuationWordData

/-! Pure original rational-table input and its literal word encoding. Declarations and proofs are moved unchanged from their original
facades; those facades import this core. -/

set_option autoImplicit false

namespace FairDivision.FE

/-- Original rational table input at a chosen fixed positive agent count. -/
structure FixedAgentProductInput (n : ℕ) where
  m : ℕ
  values : Fin n → Fin m → ℚ

/-- The canonical grouped valuation words read by the preprocessor. -/
def fixedAgentProductInputWords
    {n : ℕ} (a : FixedAgentProductInput n) : List ℕ :=
  fixedAgentValuationWordTape a.values

end FairDivision.FE
