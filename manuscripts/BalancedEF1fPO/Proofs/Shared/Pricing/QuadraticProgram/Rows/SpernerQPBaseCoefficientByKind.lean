import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseCoefficientNumeric
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowKindRAM
import Mathlib.Tactic

/-!
# FE base coefficient after fixed row-family classification

The eight constant-size RAM branches consume a family code and its local
row index. This theorem identifies their pure value with the natural-index
matrix coefficient. The dual family's quotient and remainder use its local
index, which is the original row number in that interval.


-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FairDivision.FE

open SpernerQPBaseRowKindRAM

/-- Value contract for the fixed eight-way base coefficient selector. -/
def spernerQPBaseCoefficientByKind
    (n m kind «local» c : ℕ) : ℚ :=
  if kind = 0 then
    if c < n then baseDelta c («local» / m)
    else if c < n + m then baseDelta (c - n) («local» % m)
    else 0
  else if kind = 1 then baseDelta c «local»
  else if kind = 2 then -baseDelta c «local»
  else if kind = 3 then baseDelta c (n + «local»)
  else if kind = 4 then -baseDelta c (n + «local»)
  else if kind = 5 then baseDelta c (n + m + «local»)
  else if kind = 6 then -baseDelta c (n + m + «local»)
  else baseDelta c (n + m + «local») - baseDelta c «local»

/-- Classification preserves the literal FE matrix coefficient. -/
theorem spernerQPBaseCoefficientByKind_correct
    (n m r c : ℕ) :
    spernerQPBaseCoefficientByKind n m
        (baseKind n m r) (baseLocal n m r) c =
      spernerQPBaseCoefficientNumeric n m r c := by
  have he0 : e0 n m = n * m := rfl
  have he1 : e1 n m = n * m + n := rfl
  have he2 : e2 n m = n * m + 2 * n := by
    dsimp only [e2, e1, e0]
    omega
  have he3 : e3 n m = n * m + 2 * n + m := by
    dsimp only [e3, e2, e1, e0]
    omega
  have he4 : e4 n m = n * m + 2 * n + 2 * m := by
    dsimp only [e4, e3, e2, e1, e0]
    omega
  have he5 : e5 n m = n * m + 3 * n + 2 * m := by
    dsimp only [e5, e4, e3, e2, e1, e0]
    omega
  have he6 : e6 n m = n * m + 4 * n + 2 * m := by
    dsimp only [e6, e5, e4, e3, e2, e1, e0]
    omega
  by_cases h0 : r < n * m
  · simp only [baseKind, baseLocal, he0, he1, he2, he3, he4, he5, he6,
      h0, ite_true, ite_false]
    simp [spernerQPBaseCoefficientByKind, spernerQPBaseCoefficientNumeric,
      h0]
  by_cases h1 : r < n * m + n
  · simp only [baseKind, baseLocal, he0, he1, he2, he3, he4, he5, he6,
      h0, h1, ite_true, ite_false]
    simp [spernerQPBaseCoefficientByKind, spernerQPBaseCoefficientNumeric,
      h0, h1]
  by_cases h2 : r < n * m + 2 * n
  · simp only [baseKind, baseLocal, he0, he1, he2, he3, he4, he5, he6,
      h0, h1, h2, ite_true, ite_false]
    simp [spernerQPBaseCoefficientByKind, spernerQPBaseCoefficientNumeric,
      h0, h1, h2]
  by_cases h3 : r < n * m + 2 * n + m
  · simp only [baseKind, baseLocal, he0, he1, he2, he3, he4, he5, he6,
      h0, h1, h2, h3, ite_true, ite_false]
    simp [spernerQPBaseCoefficientByKind, spernerQPBaseCoefficientNumeric,
      h0, h1, h2, h3]
  by_cases h4 : r < n * m + 2 * n + 2 * m
  · simp only [baseKind, baseLocal, he0, he1, he2, he3, he4, he5, he6,
      h0, h1, h2, h3, h4, ite_true, ite_false]
    simp [spernerQPBaseCoefficientByKind, spernerQPBaseCoefficientNumeric,
      h0, h1, h2, h3, h4]
  by_cases h5 : r < n * m + 3 * n + 2 * m
  · simp only [baseKind, baseLocal, he0, he1, he2, he3, he4, he5, he6,
      h0, h1, h2, h3, h4, h5, ite_true, ite_false]
    simp [spernerQPBaseCoefficientByKind, spernerQPBaseCoefficientNumeric,
      h0, h1, h2, h3, h4, h5]
  by_cases h6 : r < n * m + 4 * n + 2 * m
  · simp only [baseKind, baseLocal, he0, he1, he2, he3, he4, he5, he6,
      h0, h1, h2, h3, h4, h5, h6, ite_true, ite_false]
    simp [spernerQPBaseCoefficientByKind, spernerQPBaseCoefficientNumeric,
      h0, h1, h2, h3, h4, h5, h6]
  simp only [baseKind, baseLocal, he0, he1, he2, he3, he4, he5, he6,
    h0, h1, h2, h3, h4, h5, h6, ite_true, ite_false]
  simp [spernerQPBaseCoefficientByKind, spernerQPBaseCoefficientNumeric,
    h0, h1, h2, h3, h4, h5, h6]

end FairDivision.FE
