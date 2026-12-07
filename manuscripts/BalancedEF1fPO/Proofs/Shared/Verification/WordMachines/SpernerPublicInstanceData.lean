import ArithmeticPrograms.Rational.RationalTableBitstream

/-! Pure canonical rational-instance data. The original record and source
map are moved unchanged from the public allocation relation; acceptance
still lives in that original facade. -/

set_option autoImplicit false
namespace FairDivision.FE.SpernerPublicAllocationRelation
abbrev Word := List Bool

structure Instance where
  n : ℕ
  m : ℕ
  positive : 0 < n
  values : Fin n → Fin m → ℚ

def source (a : Instance) : Word := rationalInstanceBits a.values

end FairDivision.FE.SpernerPublicAllocationRelation
