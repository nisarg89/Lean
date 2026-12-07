import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentValuationWordData

/-! Native Section 5 input declarations, moved unchanged from the runtime owner. -/

set_option autoImplicit false
namespace FairDivision.FE.UniformIndivisibleRuntime

structure Input where
  n:ℕ
  positive:0<n
  m:ℕ
  values:Fin n→Fin m→ℚ

def words(a:Input):List ℕ:=a.n::fixedAgentValuationWordTape a.values

abbrev OneInput:={a:Input//a.n=1}

abbrev OtherInput:={a:Input//a.n≠1}

end FairDivision.FE.UniformIndivisibleRuntime
