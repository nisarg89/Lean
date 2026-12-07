import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductInputData
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductCenterData
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentRationalParameters
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalIntegerScaling
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Witnesses.SparseExplicitMinorSection5OrdinaryInputData

/-!
# Exact output data of ordinary product preprocessing

These two data definitions are moved unchanged from
`FixedAgentProductPerturbationTM2Composition`, which imports this module.
No selected-minor runtime certificate is needed to describe the output of
the preceding product-denominator and radius producer.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The ordinary selected-minor instance produced from the original
rational table by positive common-denominator scaling. -/
def fixedAgentProductOrdinaryCase
    {n : ℕ} (hn : 0 < n) (anchor : Fin n)
    (a : FixedAgentProductInput n) :
    SparseFESection5OrdinaryCase n anchor where
  m := a.m
  center := fixedAgentProductCenter a.values
  radius := fixedAgentEtaQ n a.m
    (rationalTableValueBound
      (fixedAgentProductScaledValues a.values))
  radiusPositive := fixedAgentEtaQ_pos hn

/-- Exact output words of the valuation-only preprocessor. -/
def fixedAgentProductPreprocessorOutputWords
    {n : ℕ} (hn : 0 < n) (anchor : Fin n)
    (a : FixedAgentProductInput n) : List ℕ :=
  sparseFESection5OrdinaryInputWords
    (fixedAgentProductOrdinaryCase hn anchor a)

end FairDivision.FE
