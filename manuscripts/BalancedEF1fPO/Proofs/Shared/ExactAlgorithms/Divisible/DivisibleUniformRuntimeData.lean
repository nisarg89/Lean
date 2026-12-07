import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Divisible.DivisibleFixedAgentSeedData

/-! Native Section 5 input declarations, moved unchanged from the runtime owner. -/

set_option autoImplicit false
namespace FairDivision.FE.DivisibleUniformRuntime

structure Input where
  n:ℕ
  positive:0<n
  table:DivisibleFixedAgentSeedTM2.Input n

def words(a:Input):List ℕ:=a.n::DivisibleFixedAgentSeedTM2.words a.table

abbrev NonemptyInput:={a:Input//0<a.table.m}

end FairDivision.FE.DivisibleUniformRuntime
