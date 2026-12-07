import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.LaxFiniteLPAdapter
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRecordedSignLP
import Lax109476Proofs.RecoveryArithmeticBounds
import Lax109476Proofs.WordDecoding

/-!
# Computable finite codes for the fixed-sign signed-slot LP

The six row classes occupy consecutive blocks. A signed slot is encoded as
`agent * (2 * (r + 1)) + sign * (r + 1) + rank`, using Mathlib's computable
`finProdFinEquiv` and `finTwoEquiv`. An item-slot edge appends the item as
the most significant index. This module contains no `Fintype.equivFin`.

The generic binary-size theorem below uses Lax's verified size bound. Its
coefficient-height assumptions still need to be discharged from FE's
valuation, weight, selected price, and perturbation input lengths.

-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRecordedSlotLPCode

open FairDivision.FE.LaxFiniteLP
open Lax109476.LinearProgram Lax109476.RationalEncoding
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.RationalArithmeticBounds

/-- Number of signed slots for `n` agents and `m` items. -/
def slotCount (n m : ℕ) : ℕ := n * (2 * (m / n + 1))

/-- Number of possible item-to-signed-slot arcs, including forbidden ones. -/
def edgeCount (n m : ℕ) : ℕ := m * slotCount n m

/-- The six consecutive LP row blocks. -/
def rowCount (n m : ℕ) : ℕ :=
  m + (m + (slotCount n m + (n + (n + edgeCount n m))))

/-- The signed-slot code is computable, including when `n = 0`. -/
def slotEquiv (n r : ℕ) :
    SpernerSignedSlot n r ≃ Fin (n * (2 * (r + 1))) :=
  (Equiv.prodCongr (Equiv.refl (Fin n))
    ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin (r + 1)))).trans
      finProdFinEquiv)).trans finProdFinEquiv

/-- Row-major item/slot code. -/
def edgeEquiv (n m : ℕ) :
    SpernerRecordedSlotLPEdge n m ≃ Fin (edgeCount n m) :=
  (Equiv.prodCongr (Equiv.refl (Fin m)) (slotEquiv n (m / n))).trans
    finProdFinEquiv

private abbrev RowSum (n m : ℕ) :=
  Fin m ⊕ (Fin m ⊕ (Fin (slotCount n m) ⊕
    (Fin n ⊕ (Fin n ⊕ Fin (edgeCount n m)))))

/-- A constructor-by-constructor computable equivalence to six tagged blocks. -/
def rowSumEquiv (n m : ℕ) :
    SpernerRecordedSlotLPRow n m ≃ RowSum n m where
  toFun
    | .itemLower g => .inl g
    | .itemUpper g => .inr (.inl g)
    | .slotCapacity s => .inr (.inr (.inl (slotEquiv n (m / n) s)))
    | .agentLower i => .inr (.inr (.inr (.inl i)))
    | .agentUpper i => .inr (.inr (.inr (.inr (.inl i))))
    | .forbidSign e => .inr (.inr (.inr (.inr (.inr (edgeEquiv n m e)))))
  invFun
    | .inl g => .itemLower g
    | .inr (.inl g) => .itemUpper g
    | .inr (.inr (.inl s)) => .slotCapacity ((slotEquiv n (m / n)).symm s)
    | .inr (.inr (.inr (.inl i))) => .agentLower i
    | .inr (.inr (.inr (.inr (.inl i)))) => .agentUpper i
    | .inr (.inr (.inr (.inr (.inr e)))) => .forbidSign ((edgeEquiv n m).symm e)
  left_inv := by
    intro row
    cases row <;> simp
  right_inv := by
    intro x
    rcases x with g | x
    · rfl
    rcases x with g | x
    · rfl
    rcases x with s | x
    · exact congrArg (fun y => Sum.inr (Sum.inr (Sum.inl y)))
        ((slotEquiv n (m / n)).apply_symm_apply s)
    rcases x with i | x
    · rfl
    rcases x with i | e
    · rfl
    · simp

private def tailTwo (n m : ℕ) :
    (Fin n ⊕ Fin (edgeCount n m)) ≃ Fin (n + edgeCount n m) :=
  finSumFinEquiv

private def tailThree (n m : ℕ) :
    (Fin n ⊕ (Fin n ⊕ Fin (edgeCount n m))) ≃
      Fin (n + (n + edgeCount n m)) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) (tailTwo n m)).trans
    finSumFinEquiv

private def tailFour (n m : ℕ) :
    (Fin (slotCount n m) ⊕
      (Fin n ⊕ (Fin n ⊕ Fin (edgeCount n m)))) ≃
      Fin (slotCount n m + (n + (n + edgeCount n m))) :=
  (Equiv.sumCongr (Equiv.refl (Fin (slotCount n m))) (tailThree n m)).trans
    finSumFinEquiv

private def tailFive (n m : ℕ) :
    (Fin m ⊕ (Fin (slotCount n m) ⊕
      (Fin n ⊕ (Fin n ⊕ Fin (edgeCount n m))))) ≃
      Fin (m + (slotCount n m + (n + (n + edgeCount n m)))) :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) (tailFour n m)).trans
    finSumFinEquiv

/-- Consecutive computable row code; its inverse decodes the row class. -/
def rowEquiv (n m : ℕ) :
    SpernerRecordedSlotLPRow n m ≃ Fin (rowCount n m) :=
  (rowSumEquiv n m).trans
    ((Equiv.sumCongr (Equiv.refl (Fin m)) (tailFive n m)).trans
      finSumFinEquiv)

/-- The concrete FE program supplied to the exact Lax solver. -/
def program {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool) :
    Program ℚ (rowCount n m) (edgeCount n m) :=
  toLaxProgram (rowEquiv n m) (edgeEquiv n m)
    (spernerRecordedSlotLPA sign) spernerRecordedSlotLPB
    (spernerRecordedSlotLPCost v alpha price eps sign)

/-- The logical word count is independent of coefficient magnitudes. -/
theorem encodeProgram_length {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool) :
    (encodeProgram (program v alpha price eps sign)).length =
      2 + 3 * (rowCount n m * edgeCount n m +
        rowCount n m + edgeCount n m) := by
  rw [Lax109476Proofs.WordDecoding.encodeProgram_rows]
  simp only [List.length_cons, List.length_append,
    Lax109476Proofs.WordDecoding.encodeRows_length,
    Lax109476Proofs.WordDecoding.encodeVector_length,
    Nat.mul_assoc]
  omega

/-- A polynomial binary-size bound for the exact serialized LP, once all
matrix, RHS, and cost coefficients have a common numeric-height bound. -/
theorem encodeProgram_bitSize_le_of_height {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (B : ℕ)
    (hA : ∀ i j, Height ((program v alpha price eps sign).A i j) B)
    (hb : ∀ i, Height ((program v alpha price eps sign).b i) B)
    (hc : ∀ j, Height ((program v alpha price eps sign).c j) B) :
    bitSize (encodeProgram (program v alpha price eps sign)) ≤
      rowCount n m + edgeCount n m + 2 +
        (rowCount n m * edgeCount n m + rowCount n m + edgeCount n m) *
          (4 + 2 * B.size) := by
  exact Lax109476Proofs.RecoveryArithmeticBounds.program_height_size
    (program v alpha price eps sign) B hA hb hc

end FairDivision.FE.SpernerRecordedSlotLPCode
