import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotQueryCoefficients
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotCommonRows
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPFiniteUpperProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotLPCode
import Mathlib.Tactic

/-!
# Constructive fixed-block codes for the common-label LP

Every finite index is coded by the manuscript's existing QP and slot-flow
codes, sums and products of `Fin`, and literal unit blocks. No generic
noncomputable finite enumeration is used by the query/row coordinate code.
Source writing only;
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRecordedSlotCommonLP

open FairDivision.FE

abbrev QueryVar (n m : ℕ) := SpernerRecordedSlotQueryVar n m
abbrev Var (n m : ℕ) := Unit ⊕ (Fin n × QueryVar n m)

inductive Row (n m : ℕ) where
  | objectiveNonnegative
  | region (label : Fin n) (row : SpernerRecordedSlotCommonRow n m)
  | simplexNonnegative (label coordinate : Fin n)
  | simplexLower (label : Fin n)
  | simplexUpper (label : Fin n)
  | coincidence (left right coordinate : Fin n)
  deriving DecidableEq, Fintype

private def unitCode : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv := by intro a; cases a; rfl
  right_inv := by intro a; apply Fin.ext; omega

private def sumCode {A B : Type*} {a b : ℕ}
    (ea : A ≃ Fin a) (eb : B ≃ Fin b) : (A ⊕ B) ≃ Fin (a + b) :=
  (Equiv.sumCongr ea eb).trans finSumFinEquiv

private def prodCode {A B : Type*} {a b : ℕ}
    (ea : A ≃ Fin a) (eb : B ≃ Fin b) : (A × B) ≃ Fin (a * b) :=
  (Equiv.prodCongr ea eb).trans finProdFinEquiv

private def queryVarSum (n m : ℕ) : QueryVar n m ≃
    (Fin n ⊕ (SpernerQPVar n m ⊕
      (SpernerQPRow n m ⊕ SpernerRecordedSlotLPRow n m))) where
  toFun
    | .weight i => .inl i
    | .qp c => .inr (.inl c)
    | .kktMultiplier r => .inr (.inr (.inl r))
    | .slotMultiplier r => .inr (.inr (.inr r))
  invFun
    | .inl i => .weight i
    | .inr (.inl c) => .qp c
    | .inr (.inr (.inl r)) => .kktMultiplier r
    | .inr (.inr (.inr r)) => .slotMultiplier r
  left_inv := by intro a; cases a <;> rfl
  right_inv := by intro a; rcases a with a | a | a | a <;> rfl

def queryVarCount (n m : ℕ) : ℕ := n + (spernerQPVarCount n m +
  (spernerQPRowCount n m + SpernerRecordedSlotLPCode.rowCount n m))

def queryVarCode (n m : ℕ) : QueryVar n m ≃ Fin (queryVarCount n m) :=
  (queryVarSum n m).trans (sumCode (Equiv.refl (Fin n))
    (sumCode (spernerQPVarFinEquiv n m)
      (sumCode (spernerQPRowFinEquiv n m) (SpernerRecordedSlotLPCode.rowEquiv n m))))

private abbrev QueryRowSum (n m : ℕ) := (SpernerQPRow n m ⊕ (SpernerQPRow n m ⊕ (SpernerQPRow n m ⊕ (SpernerQPRow n m ⊕ (SpernerQPVar n m ⊕ (SpernerQPVar n m ⊕ (Fin m ⊕ (SpernerRecordedSlotLPRow n m ⊕ (SpernerRecordedSlotLPEdge n m ⊕ Unit)))))))))

private def queryRowSum (n m : ℕ) : SpernerRecordedSlotQueryRow n m ≃ QueryRowSum n m where
  toFun
    | .qp a => .inl a
    | .kktNonnegative a => .inr (.inl a)
    | .activeLower a => .inr (.inr (.inl a))
    | .activeUpper a => .inr (.inr (.inr (.inl a)))
    | .stationarityLower a => .inr (.inr (.inr (.inr (.inl a))))
    | .stationarityUpper a => .inr (.inr (.inr (.inr (.inr (.inl a)))))
    | .priceSign a => .inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))
    | .slotDualNonnegative a => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
    | .slotDualColumn a => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))
    | .slotDualValue => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (())))))))))
  invFun
    | .inl a => .qp a
    | .inr (.inl a) => .kktNonnegative a
    | .inr (.inr (.inl a)) => .activeLower a
    | .inr (.inr (.inr (.inl a))) => .activeUpper a
    | .inr (.inr (.inr (.inr (.inl a)))) => .stationarityLower a
    | .inr (.inr (.inr (.inr (.inr (.inl a))))) => .stationarityUpper a
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))) => .priceSign a
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))) => .slotDualNonnegative a
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))) => .slotDualColumn a
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (a))))))))) => .slotDualValue
  left_inv := by intro a; cases a <;> rfl
  right_inv := by
    intro a
    rcases a with a | a | a | a | a | a | a | a | a | a
    all_goals first | rfl | (cases a; rfl)

def queryRowCount (n m : ℕ) : ℕ := (spernerQPRowCount n m + (spernerQPRowCount n m + (spernerQPRowCount n m + (spernerQPRowCount n m + (spernerQPVarCount n m + (spernerQPVarCount n m + (m + (SpernerRecordedSlotLPCode.rowCount n m + (SpernerRecordedSlotLPCode.edgeCount n m + 1)))))))))

def queryRowCode (n m : ℕ) : SpernerRecordedSlotQueryRow n m ≃ Fin (queryRowCount n m) :=
  (queryRowSum n m).trans (sumCode (spernerQPRowFinEquiv n m) (sumCode (spernerQPRowFinEquiv n m) (sumCode (spernerQPRowFinEquiv n m) (sumCode (spernerQPRowFinEquiv n m) (sumCode (spernerQPVarFinEquiv n m) (sumCode (spernerQPVarFinEquiv n m) (sumCode (Equiv.refl (Fin m)) (sumCode (SpernerRecordedSlotLPCode.rowEquiv n m) (sumCode (SpernerRecordedSlotLPCode.edgeEquiv n m) unitCode)))))))))

private def commonRowSum (n m : ℕ) : SpernerRecordedSlotCommonRow n m ≃
    (SpernerRecordedSlotQueryRow n m ⊕ ((Fin n × Fin n) ⊕ Fin n)) where
  toFun
    | .query r => .inl r
    | .branch i j => .inr (.inl (i, j))
    | .label k => .inr (.inr k)
  invFun
    | .inl r => .query r
    | .inr (.inl (i, j)) => .branch i j
    | .inr (.inr k) => .label k
  left_inv := by intro a; cases a <;> rfl
  right_inv := by intro a; rcases a with a | ⟨i,j⟩ | k <;> rfl

def commonRowCount (n m : ℕ) : ℕ := queryRowCount n m + (n * n + n)

def commonRowCode (n m : ℕ) : SpernerRecordedSlotCommonRow n m ≃ Fin (commonRowCount n m) :=
  (commonRowSum n m).trans (sumCode (queryRowCode n m)
    (sumCode (prodCode (Equiv.refl (Fin n)) (Equiv.refl (Fin n))) (Equiv.refl (Fin n))))

private abbrev RowSum (n m : ℕ) := Unit ⊕ ((Fin n × SpernerRecordedSlotCommonRow n m) ⊕
  ((Fin n × Fin n) ⊕ (Fin n ⊕ (Fin n ⊕ (Fin n × (Fin n × Fin n))))))

private def rowSum (n m : ℕ) : Row n m ≃ RowSum n m where
  toFun
    | .objectiveNonnegative => .inl ()
    | .region i r => .inr (.inl (i, r))
    | .simplexNonnegative i k => .inr (.inr (.inl (i, k)))
    | .simplexLower i => .inr (.inr (.inr (.inl i)))
    | .simplexUpper i => .inr (.inr (.inr (.inr (.inl i))))
    | .coincidence i j k => .inr (.inr (.inr (.inr (.inr (i, (j, k))))))
  invFun
    | .inl _ => .objectiveNonnegative
    | .inr (.inl (i, r)) => .region i r
    | .inr (.inr (.inl (i, k))) => .simplexNonnegative i k
    | .inr (.inr (.inr (.inl i))) => .simplexLower i
    | .inr (.inr (.inr (.inr (.inl i)))) => .simplexUpper i
    | .inr (.inr (.inr (.inr (.inr (i, (j, k)))))) => .coincidence i j k
  left_inv := by intro a; cases a <;> rfl
  right_inv := by
    intro a
    rcases a with u | ⟨i,r⟩ | ⟨i,k⟩ | i | i | ⟨i,j,k⟩ <;>
      first | rfl | (cases u; rfl)

def rowCount (n m : ℕ) : ℕ :=
  1 + (n * commonRowCount n m + (n * n + (n + (n + n * (n * n)))))

def rowCode (n m : ℕ) : Row n m ≃ Fin (rowCount n m) :=
  (rowSum n m).trans (sumCode unitCode
    (sumCode (prodCode (Equiv.refl (Fin n)) (commonRowCode n m))
      (sumCode (prodCode (Equiv.refl (Fin n)) (Equiv.refl (Fin n)))
        (sumCode (Equiv.refl (Fin n))
          (sumCode (Equiv.refl (Fin n))
            (prodCode (Equiv.refl (Fin n))
              (prodCode (Equiv.refl (Fin n)) (Equiv.refl (Fin n)))))))))

def freeColumnCount (n m : ℕ) : ℕ := 1 + n * queryVarCount n m

def freeColumnCode (n m : ℕ) : Var n m ≃ Fin (freeColumnCount n m) :=
  sumCode unitCode (prodCode (Equiv.refl (Fin n)) (queryVarCode n m))

theorem card_rows (n m : ℕ) : Fintype.card (Row n m) = rowCount n m := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (rowCode n m)

theorem card_freeColumns (n m : ℕ) : Fintype.card (Var n m) = freeColumnCount n m := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (freeColumnCode n m)

/-- A coarse dimension-only polynomial envelope, valid also when n=0. -/
theorem code_counts_le (n m : ℕ) :
    rowCount n m ≤ 256 * (n + 1) ^ 3 * (m + 1) ^ 2 ∧
      freeColumnCount n m ≤ 64 * (n + 1) ^ 2 * (m + 1) ^ 2 := by
  have hdiv : m / n ≤ m := Nat.div_le_self m n
  have hslots : SpernerRecordedSlotLPCode.slotCount n m ≤ 2 * n * (m + 1) := by
    unfold SpernerRecordedSlotLPCode.slotCount
    nlinarith
  have hedges : SpernerRecordedSlotLPCode.edgeCount n m ≤ 2 * n * m * (m + 1) := by
    unfold SpernerRecordedSlotLPCode.edgeCount
    nlinarith
  unfold rowCount freeColumnCount commonRowCount queryRowCount queryVarCount
    SpernerRecordedSlotLPCode.rowCount spernerQPRowCount spernerQPVarCount
  constructor <;> nlinarith [Nat.zero_le (n * m), Nat.zero_le (n ^ 2 * m ^ 2)]

end FairDivision.FE.SpernerRecordedSlotCommonLP
