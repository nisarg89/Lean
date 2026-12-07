import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentFullPreprocessorBounded
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaExpressionFit

/-!
# Complete source-level RAM Spec of the FE ordinary preprocessor

The explicit RAM base includes every eta arithmetic subexpression.
Consequently the four bounded-evaluation premises of the preceding
module are discharged by the concrete expression proofs. This theorem
has no theorem-valued input premise. It is still
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- One fixed-agent IMP+ command produces the exact ordinary selected-
minor logical tape from the valuation-only input with a concrete
instruction bound. -/
theorem fixedAgentFullOrdinaryPreprocessor_finalRAM_spec
    {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) :
    let L := rationalTableInputBits v
    let M := fixedAgentProductScaleM L
    let B := fixedAgentFullPreprocessorBase v
    Spec B
      (fun σ =>
        σ.inp = fixedAgentValuationWordTape v ∧
        σ.arrs "fe.reference.s" = List.replicate (n * m) 0 ∧
        σ.arrs "fe.reference.n" = List.replicate (n * m) 0 ∧
        σ.arrs "fe.reference.d" = List.replicate (n * m) 0 ∧
        (σ.arrs "fe.scaled.s").length = n * m ∧
        (σ.arrs "fe.scaled.n").length = n * m ∧
        (σ.arrs "fe.scaled.d").length = n * m)
      (fixedAgentFullOrdinaryPreprocessor n)
      (fun σ τ =>
        τ.out = σ.out ++
          sparseFEOrdinaryWordTape
            (fixedAgentProductCenter v)
            (fixedAgentEtaQ n m
              (rationalTableValueBound
                (fixedAgentProductScaledValues v))) ∧
        τ.inp = [])
      (((36 * (n * m) + 32) + 2 +
        ((13 * (n * m) + 8) + 2 +
          ((72 * M.size + 135) * (n * m) + 26))) +
        (16 * (n * m) + 10) +
        (24 * (n + 1) + 206) +
        (33 * (n * m) + 45)) := by
  let V := rationalTableValueBound
    (fixedAgentProductScaledValues v)
  let B := fixedAgentFullPreprocessorBase v
  have hFit : FixedAgentEtaArithmeticFit B n m V :=
    fixedAgentEtaArithmeticFit_of_envelope B n m V
      (fixedAgentFullPreprocessorBase_etaEnvelope v)
  exact fixedAgentFullOrdinaryPreprocessor_bounded_spec hn v
    (fixedAgentEtaBaseExpr_evalB B n m V hFit)
    (fixedAgentEtaGramExpr_evalB B n m V hFit)
    (fixedAgentEtaRhoFactorExpr_evalB B n m V hFit)
    (fixedAgentEtaDenominatorExpr_evalB B n m V hFit)

end FairDivision.FE
