import ArithmeticPrograms.LinearProgramming.LaxProgramRamWriter
import Mathlib.Data.List.GetD

/-!
# One indexed entry of a flat rational LP tape

The generic builder's selector sees one index in the concatenation of the
row-major matrix, RHS vector, and objective vector.  This three-way formula
is independent of the FE KKT row logic and fixes the exact arithmetic index
contract for a future costed RAM selector.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476.LinearProgram

/-- Exact matrix/RHS/objective entry at a flat LP datum index. -/
def flatProgramDatum {r s : ℕ} (P : Program ℚ r s)
    (i : Fin (r * s + r + s)) : ℚ :=
  if hA : i.val < r * s then
    P.A ((⟨i.val, hA⟩ : Fin (r*s)).divNat) ((⟨i.val, hA⟩ : Fin (r*s)).modNat)
  else if hb : i.val < r * s + r then
    P.b ⟨i.val - r * s, by omega⟩
  else
    P.c ⟨i.val - (r * s + r), by omega⟩

theorem flatProgramData_getD_eq_datum {r s : ℕ}
    (P : Program ℚ r s)
    (i : Fin (r * s + r + s)) :
    (flatProgramData P).getD i.val 0 =
      flatProgramDatum P i := by
  unfold flatProgramData flatProgramDatum
  by_cases hA : i.val < r * s
  · simp only [dif_pos hA]
    rw [List.getD_append
      ((List.ofFn fun k : Fin (r * s) => P.A k.divNat k.modNat) ++
        List.ofFn P.b)
      (List.ofFn P.c) 0 i.val (by simp; omega)]
    rw [List.getD_append
      (List.ofFn fun k : Fin (r * s) => P.A k.divNat k.modNat)
      (List.ofFn P.b) 0 i.val (by simpa using hA)]
    simp [hA]
  · by_cases hb : i.val < r * s + r
    · simp only [dif_neg hA, dif_pos hb]
      rw [List.getD_append
        ((List.ofFn fun k : Fin (r * s) => P.A k.divNat k.modNat) ++
          List.ofFn P.b)
        (List.ofFn P.c) 0 i.val (by simp; omega)]
      rw [List.getD_append_right
        (List.ofFn fun k : Fin (r * s) => P.A k.divNat k.modNat)
        (List.ofFn P.b) 0 i.val (by simp; omega)]
      have hi : i.val - r * s < r := by omega
      simp [hi]
    · simp only [dif_neg hA, dif_neg hb]
      rw [List.getD_append_right
        ((List.ofFn fun k : Fin (r * s) => P.A k.divNat k.modNat) ++
          List.ofFn P.b)
        (List.ofFn P.c) 0 i.val (by simp; omega)]
      have hi : i.val - (r * s + r) < s := by
        have := i.isLt
        omega
      simp [hi]

end FairDivision.Optimization
