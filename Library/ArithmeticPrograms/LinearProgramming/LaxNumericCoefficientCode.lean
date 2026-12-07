import Lax109476.RationalEncoding

/-! The original literal/signed-bank coefficient code, moved once from
`FE.ComparisonPrefixLaxNumericCoefficient`. The comparison writer reexports
these unchanged names; the divisible writer needs no comparison decoder or
Pareto source-bank machine to interpret this pure three-field codec. -/

set_option autoImplicit false

namespace FairDivision.FE

/-- `kind` 0,1,2 are literal zero, one, minus one;
`kind` 3 selects a signed cell of the comparison source bank. -/
structure ComparisonLaxNumericCode where
  kind : ℕ
  bankIndex : ℕ
  negative : ℕ
  deriving DecidableEq

def comparisonLaxNumericValue (bank : List ℚ)
    (code : ComparisonLaxNumericCode) : ℚ :=
  if code.kind = 0 then 0
  else if code.kind = 1 then 1
  else if code.kind = 2 then -1
  else if code.negative = 1 then
    -bank.getD code.bankIndex 0
  else bank.getD code.bankIndex 0

end FairDivision.FE
