import ArithmeticPrograms.Rational.RationalTableFlatValues
import Lax109476Proofs.RamRationalArrays
import Mathlib.Tactic

/-! Pure grouped valuation words, independent of the valuation loader. Declarations and proofs are moved unchanged from their original
facades; those facades import this core. -/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476Proofs.RamRationalArrays

/-- The ordinary valuation words, before any computed radius or minor data. -/
def fixedAgentValuationWordTape {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : List ℕ :=
  let xs := List.ofFn (fixedAgentFlatRationalValues v)
  [m, xs.length] ++
    xs.map rationalSign ++
    xs.map (fun q => q.num.natAbs) ++
    xs.map (fun q => q.den)

/-- The length word used by the RAM-to-Turing input interface. -/
def fixedAgentValuationPhysicalTape {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : List ℕ :=
  let words := fixedAgentValuationWordTape v
  words.length :: words

theorem fixedAgentValuationWordTape_length {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    (fixedAgentValuationWordTape v).length = 2 + 3 * (n * m) := by
  simp [fixedAgentValuationWordTape]
  omega

theorem fixedAgentValuationPhysicalTape_length {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    (fixedAgentValuationPhysicalTape v).length = 3 + 3 * (n * m) := by
  simp only [fixedAgentValuationPhysicalTape, List.length_cons,
    fixedAgentValuationWordTape_length]
  omega

end FairDivision.FE
