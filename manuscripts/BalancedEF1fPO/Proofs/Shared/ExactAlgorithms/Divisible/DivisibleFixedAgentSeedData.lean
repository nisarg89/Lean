import Lax109476Proofs.WordDecoding

/-! Native Section 5 input declarations, moved unchanged from the runtime owner. -/

set_option autoImplicit false
namespace FairDivision.FE.DivisibleFixedAgentSeedTM2

open Lax109476Proofs.WordDecoding
structure Input (n : ℕ) where
  m : ℕ
  values : Fin n → Fin m → ℚ

def words {n : ℕ} (a : Input n) : List ℕ := a.m :: encodeRows a.values

end FairDivision.FE.DivisibleFixedAgentSeedTM2
