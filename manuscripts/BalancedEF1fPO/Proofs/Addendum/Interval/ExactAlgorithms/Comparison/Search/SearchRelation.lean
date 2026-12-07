import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Model

/-! The exact total integral search relation for interval quotas. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval

/-- Canonical integral search, with empty output on malformed or inadmissible
inputs. The relation fixes the full answer word for each admissible allocation. -/
def intervalRelation (input output : List Bool) : Prop :=
  (∃ (I : IntegralInput) (A : Allocation I.n I.m),
    input = I.word ∧ output = allocationBits A ∧
    IntegralSolution I.lo I.hi (toReal I.values) A) ∨
  ((¬ ∃ I : IntegralInput, input = I.word) ∧ output = [])

end FairDivision.FE.MixedManna.Interval
