import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaProducerCore
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaRadiusRegisters

/-!
# Fixed-agent machine for the exact manuscript radius

The integer-only denominator producer is followed by the six-instruction
canonical rational register writer. The explicit word-fit structure
collects the small bounded-expression obligations left to its final
polynomial-width lemma.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalScalars

/-- All numeric premises for the concrete denominator circuit. Each
`evalB` premise concerns a displayed IMP+ expression and can be proved
from a sufficiently large polynomial-bit word bound. -/
structure FixedAgentEtaWordFit (B n m V : ℕ) : Prop where
  one : 1 < B
  limit : n + 1 < B
  factorial : (n + 1).factorial < B
  baseOne : 1 ≤ fixedAgentEtaPowerBase n m V
  base : fixedAgentEtaPowerBase n m V < B
  power : fixedAgentEtaPowerBase n m V ^ (n + 1) < B
  denominator : fixedAgentEtaDenominator n m V < B
  baseEval : ∀ σ,
    σ.vars "family.m" = m → σ.vars "value.max" = V →
    (fixedAgentEtaBaseExpr n).evalB B σ =
      some (fixedAgentEtaPowerBase n m V)
  gramEval : ∀ σ,
    σ.vars "factorial.value" = (n + 1).factorial →
    σ.vars "power.value" =
      fixedAgentEtaPowerBase n m V ^ (n + 1) →
    (Expr.mul (.var "factorial.value")
      (.var "power.value")).evalB B σ =
      some (fixedAgentGramD n m V)
  rhoEval : ∀ σ,
    σ.vars "family.m" = m → σ.vars "value.max" = V →
    (fixedAgentEtaRhoFactorExpr n).evalB B σ =
      some (fixedAgentEtaRhoFactor n m V)
  denominatorEval : ∀ σ,
    σ.vars "family.m" = m →
    σ.vars "eta.rhoFactor" = fixedAgentEtaRhoFactor n m V →
    σ.vars "gram.value" = fixedAgentGramD n m V →
    (fixedAgentEtaDenominatorExpr n).evalB B σ =
      some (fixedAgentEtaDenominator n m V)

/-- The full fixed-n radius machine. -/
def fixedAgentEtaProgram (n : ℕ) : Com :=
  .seq (fixedAgentEtaDenominatorProgram n)
    fixedAgentEtaRadiusRegisterProgram

/-- The exact manuscript radius is produced in a number of RAM
instructions linear in the fixed agent count. -/
theorem fixedAgentEtaProgram_spec
    (B n m V : ℕ) (hn : 0 < n)
    (hFit : FixedAgentEtaWordFit B n m V) :
    Spec B
      (fun σ => σ.vars "family.m" = m ∧
        σ.vars "value.max" = V)
      (fixedAgentEtaProgram n)
      (fun σ τ =>
        Value "fe.radius" (fixedAgentEtaQ n m V) τ ∧
        τ.vars "family.m" = m ∧
        τ.vars "value.max" = V ∧
        τ.arrs = σ.arrs)
      (24 * (n + 1) + 206) := by
  have hCore := fixedAgentEtaDenominatorProgram_spec
    B n m V hFit.one hFit.limit hFit.factorial
    hFit.baseOne hFit.base hFit.power
    hFit.baseEval hFit.gramEval hFit.rhoEval
    hFit.denominatorEval
  have hRadius := fixedAgentEtaRadiusRegisterProgram_spec
    B n m V hn hFit.one hFit.denominator
  intro σ hInput
  obtain ⟨υ, hrCore, hDenυ, hmυ, hVυ⟩ := hCore σ hInput
  obtain ⟨τ, hrRadius, hValueτ, _⟩ := hRadius υ hDenυ
  have hmτ : τ.vars "family.m" = m := by
    rw [hrRadius.frame_var "family.m" (by decide)]
    exact hmυ
  have hVτ : τ.vars "value.max" = V := by
    rw [hrRadius.frame_var "value.max" (by decide)]
    exact hVυ
  have hArrτ : τ.arrs = σ.arrs := by
    rw [hrRadius.frame_arrs_eqOn (by decide),
      hrCore.frame_arrs_eqOn (by
        simp only [fixedAgentEtaDenominatorProgram,
          Lax109476Proofs.RamNaturalPower.factorial,
          Lax109476Proofs.RamNaturalPower.factorialStep,
          Lax109476Proofs.RamNaturalPower.power,
          Lax109476Proofs.RamNaturalPower.powerStep,
          Com.warrs, List.append_nil])]
  exact ⟨τ, by simpa [fixedAgentEtaProgram,
      Nat.add_assoc] using hrCore.seq hrRadius,
    hValueτ, hmτ, hVτ, hArrτ⟩

end FairDivision.FE
