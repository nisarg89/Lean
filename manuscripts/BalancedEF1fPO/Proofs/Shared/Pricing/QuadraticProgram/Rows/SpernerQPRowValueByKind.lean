import Mathlib.Data.List.GetD
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowKindCorrect
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPDualRowDivMod
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPMatrix
import Mathlib.Tactic

/-!
# Numeric FE row values at the canonicalized approximate point

A RAM row-family selector needs at most two point coordinates. The three
positive-part families use `max(ξ,0)` even if the input's auxiliary
positive-part array differs. This is the pure value contract for the
costed slack producer.


-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FairDivision.FE

private def getXi {n m : ℕ}
    (x : SpernerRationalQPPoint n m) (i : ℕ) : ℚ :=
  (List.ofFn x.xi).getD i 0

private def getPrice {n m : ℕ}
    (x : SpernerRationalQPPoint n m) (g : ℕ) : ℚ :=
  (List.ofFn x.price).getD g 0

/-- The value of a literal FE QP inequality from its kind and local index. -/
def spernerQPRowValueByKind {n m : ℕ}
    (x : SpernerRationalQPPoint n m)
    (kind «local» : ℕ) : ℚ :=
  if kind = 0 then getXi x («local» / m) + getPrice x («local» % m)
  else if kind = 1 then getXi x «local»
  else if kind = 2 then -getXi x «local»
  else if kind = 3 then getPrice x «local»
  else if kind = 4 then -getPrice x «local»
  else if kind = 5 then max (getXi x «local») 0
  else if kind = 6 then -(max (getXi x «local») 0)
  else max (getXi x «local») 0 - getXi x «local»

private theorem xi_getD {n m : ℕ}
    (x : SpernerRationalQPPoint n m) (i : Fin n) :
    getXi x i.val = x.xi i := by
  unfold getXi
  rw [List.getD_eq_getElem (List.ofFn x.xi) 0
    (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

private theorem price_getD {n m : ℕ}
    (x : SpernerRationalQPPoint n m) (g : Fin m) :
    getPrice x g.val = x.price g := by
  unfold getPrice
  rw [List.getD_eq_getElem (List.ofFn x.price) 0
    (by simpa only [List.length_ofFn] using g.isLt)]
  simp only [List.getElem_ofFn]

theorem spernerQPRowValueByKind_correct {n m : ℕ}
    (x : SpernerRationalQPPoint n m)
    (row : SpernerQPRow n m) :
    spernerQPRowValueByKind x
      (SpernerQPBaseRowKindRAM.baseKind n m
        ((spernerQPRowFinEquiv n m) row).val)
      (SpernerQPBaseRowKindRAM.baseLocal n m
        ((spernerQPRowFinEquiv n m) row).val) =
      spernerQPRowValue row (spernerQPPositivePart x) := by
  cases row with
  | dual i g =>
      obtain ⟨hk, hl⟩ := spernerQPBaseRowKind_dual (n := n) (m := m) i g
      simp [hk, hl, spernerQPRowValueByKind,
        spernerQP_dual_row_quotient,
        spernerQP_dual_row_remainder, Nat.mod_eq_of_lt g.isLt,
        xi_getD, price_getD,
        spernerQPRowValue, spernerQPPositivePart]
  | xiLower i =>
      obtain ⟨hk, hl⟩ := spernerQPBaseRowKind_xiLower (n := n) (m := m) i
      simp [hk, hl, spernerQPRowValueByKind,
        xi_getD, spernerQPRowValue, spernerQPPositivePart]
  | xiUpper i =>
      obtain ⟨hk, hl⟩ := spernerQPBaseRowKind_xiUpper (n := n) (m := m) i
      simp [hk, hl, spernerQPRowValueByKind,
        xi_getD, spernerQPRowValue, spernerQPPositivePart]
  | priceLower g =>
      obtain ⟨hk, hl⟩ := spernerQPBaseRowKind_priceLower (n := n) (m := m) g
      simp [hk, hl, spernerQPRowValueByKind,
        price_getD, spernerQPRowValue, spernerQPPositivePart]
  | priceUpper g =>
      obtain ⟨hk, hl⟩ := spernerQPBaseRowKind_priceUpper (n := n) (m := m) g
      simp [hk, hl, spernerQPRowValueByKind,
        price_getD, spernerQPRowValue, spernerQPPositivePart]
  | positiveLower i =>
      obtain ⟨hk, hl⟩ := spernerQPBaseRowKind_positiveLower (n := n) (m := m) i
      simp [hk, hl, spernerQPRowValueByKind,
        xi_getD, spernerQPRowValue, spernerQPPositivePart]
  | positiveUpper i =>
      obtain ⟨hk, hl⟩ := spernerQPBaseRowKind_positiveUpper (n := n) (m := m) i
      simp [hk, hl, spernerQPRowValueByKind,
        xi_getD, spernerQPRowValue, spernerQPPositivePart]
  | positiveAboveXi i =>
      obtain ⟨hk, hl⟩ := spernerQPBaseRowKind_positiveAboveXi (n := n) (m := m) i
      simp [hk, hl, spernerQPRowValueByKind,
        xi_getD, spernerQPRowValue, spernerQPPositivePart]

end FairDivision.FE
