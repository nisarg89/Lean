import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentFullPreprocessorNumericWidth
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentFullOrdinaryPreprocessorRAMCore
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaNumericFit

/-!
# Original-input numeric specialization of the FE preprocessor

The general counted pipeline has many elementary word-fit premises.
This specialization discharges all of them from one explicit base
computed from the original table. The four remaining `evalB` premises
are the nested arithmetic-expression fit lemmas for that base.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RationalArithmeticBounds

/-- The bounded whole preprocessor, conditional only on the four
syntactic eta-expression evaluations. -/
theorem fixedAgentFullOrdinaryPreprocessor_bounded_spec
    {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ)
    (hBaseEval : ∀ σ,
      σ.vars "family.m" = m →
      σ.vars "value.max" =
        rationalTableValueBound
          (fixedAgentProductScaledValues v) →
      (fixedAgentEtaBaseExpr n).evalB
        (fixedAgentFullPreprocessorBase v) σ =
        some (fixedAgentEtaPowerBase n m
          (rationalTableValueBound
            (fixedAgentProductScaledValues v))))
    (hGramEval : ∀ σ,
      σ.vars "factorial.value" = (n + 1).factorial →
      σ.vars "power.value" =
        fixedAgentEtaPowerBase n m
          (rationalTableValueBound
            (fixedAgentProductScaledValues v)) ^ (n + 1) →
      (Expr.mul (.var "factorial.value")
        (.var "power.value")).evalB
          (fixedAgentFullPreprocessorBase v) σ =
        some (fixedAgentGramD n m
          (rationalTableValueBound
            (fixedAgentProductScaledValues v))))
    (hRhoEval : ∀ σ,
      σ.vars "family.m" = m →
      σ.vars "value.max" =
        rationalTableValueBound
          (fixedAgentProductScaledValues v) →
      (fixedAgentEtaRhoFactorExpr n).evalB
        (fixedAgentFullPreprocessorBase v) σ =
        some (fixedAgentEtaRhoFactor n m
          (rationalTableValueBound
            (fixedAgentProductScaledValues v))))
    (hDenEval : ∀ σ,
      σ.vars "family.m" = m →
      σ.vars "eta.rhoFactor" =
        fixedAgentEtaRhoFactor n m
          (rationalTableValueBound
            (fixedAgentProductScaledValues v)) →
      σ.vars "gram.value" =
        fixedAgentGramD n m
          (rationalTableValueBound
            (fixedAgentProductScaledValues v)) →
      (fixedAgentEtaDenominatorExpr n).evalB
        (fixedAgentFullPreprocessorBase v) σ =
        some (fixedAgentEtaDenominator n m
          (rationalTableValueBound
            (fixedAgentProductScaledValues v)))) :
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
  dsimp
  let L := rationalTableInputBits v
  let M := fixedAgentProductScaleM L
  let B := fixedAgentFullPreprocessorBase v
  let V := rationalTableValueBound
    (fixedAgentProductScaledValues v)
  have hNumeric := fixedAgentFullPreprocessorBase_numeric v
  have hInputHeight : ∀ q ∈
      List.ofFn (fixedAgentFlatRationalValues v),
      Height q M := by
    intro q hq
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
    exact fixedAgentFlatRational_height_le_inputBits
      v L le_rfl t
  have hIndexHeight : ∀ t,
      Height (fixedAgentFlatRationalValues v t) M :=
    fixedAgentFlatRational_height_le_inputBits v L le_rfl
  have hProduct : fixedAgentProductDenominator v ≤ M :=
    fixedAgentProductDenominator_le_inputBound v L le_rfl
  have hEtaNumeric := fixedAgentEta_numericFit_of_den_lt
    B n m V hn hNumeric.2.2.2.2.2.2
  have hFit : FixedAgentEtaWordFit B n m V :=
    ⟨hEtaNumeric.1,
      hEtaNumeric.2.1,
      hEtaNumeric.2.2.1,
      hEtaNumeric.2.2.2.1,
      hEtaNumeric.2.2.2.2.1,
      hEtaNumeric.2.2.2.2.2,
      hNumeric.2.2.2.2.2.2,
      hBaseEval, hGramEval, hRhoEval, hDenEval⟩
  exact fixedAgentFullOrdinaryPreprocessor_spec hn v
    B M (fixedAgentScaledHeight L)
    hNumeric.1 hNumeric.2.1
    hNumeric.2.2.1 hNumeric.2.2.2.1
    (by
      dsimp only [M, fixedAgentProductScaleM]
      exact Nat.one_le_pow (L + 2) 2 (by decide))
    hNumeric.2.2.2.2.1
    hInputHeight hIndexHeight hProduct
    hNumeric.2.2.2.2.2.1
    (fixedAgentFullPreprocessor_scaled_height v)
    (fixedAgentFullPreprocessor_scaled_word_fit v)
    hFit

end FairDivision.FE
