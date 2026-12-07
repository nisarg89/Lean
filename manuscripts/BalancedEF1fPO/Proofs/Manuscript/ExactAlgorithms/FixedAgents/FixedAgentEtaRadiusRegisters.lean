import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaDenominatorBits
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaProducerCore
import Lax109476Proofs.RamRationalScalars

/-!
# Canonical radius registers from the integer denominator

The proved reciprocal identity shows that the explicit FE radius has
canonical words `(0,1,D)`. This six-instruction command copies the
computed natural denominator into the scalar representation consumed
by the ordinary selected-minor writer.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars

/-- Store the canonical sign, numerator, and computed denominator. -/
def fixedAgentEtaRadiusRegisterProgram : Com :=
  .seq (.assign "fe.radius.s" (.lit 0))
    (.seq (.assign "fe.radius.n" (.lit 1))
      (.assign "fe.radius.d" (.var "eta.denominator")))

/-- The three stored fields represent the exact manuscript radius. -/
theorem fixedAgentEtaRadiusRegisterProgram_spec
    (B n m V : ℕ) (hn : 0 < n)
    (hOne : 1 < B)
    (hDenB : fixedAgentEtaDenominator n m V < B) :
    Spec B
      (fun σ => σ.vars "eta.denominator" =
        fixedAgentEtaDenominator n m V)
      fixedAgentEtaRadiusRegisterProgram
      (fun _ τ =>
        Value "fe.radius" (fixedAgentEtaQ n m V) τ ∧
        τ.vars "eta.denominator" =
          fixedAgentEtaDenominator n m V)
      6 := by
  let D := fixedAgentEtaDenominator n m V
  let q := fixedAgentEtaQ n m V
  have hNum : q.num = 1 :=
    fixedAgentEtaQ_num_eq_one (m := m) (V := V) hn
  have hDen : q.den = D :=
    fixedAgentEtaQ_den_eq (m := m) (V := V) hn
  have hSign : rationalSign q = 0 := by
    simp [rationalSign, hNum]
  have hCanonical := canonical_fractionValue q
  rw [hSign, hNum, hDen] at hCanonical
  have hSName : "fe.radius" ++ ".s" = "fe.radius.s" := by decide
  have hNName : "fe.radius" ++ ".n" = "fe.radius.n" := by decide
  have hDName : "fe.radius" ++ ".d" = "fe.radius.d" := by decide
  intro σ hInput
  run_vcg
  all_goals simp_all [fixedAgentEtaRadiusRegisterProgram,
    Value, D, q, Env.setVar, hCanonical]

end FairDivision.FE
