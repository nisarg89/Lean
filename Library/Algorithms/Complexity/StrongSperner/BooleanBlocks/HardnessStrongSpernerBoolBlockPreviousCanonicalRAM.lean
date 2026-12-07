import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockPreviousRoleRAM
import Mathlib.Tactic

/-!
# Canonical previous-result roles for all seven source gate kinds

The generic guarded indexed reader is instantiated twice: once for
the first earlier Boolean result (kinds 3–6), once for the second
(kinds 4–6). Unused roles are the constant zero-wire address.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockPreviousCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerBoolBlockDecisionCorrect
open StrongSpernerBoolBlockPreviousRoleRAM

theorem firstPreviousAddress_valid
    {inputs gates : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (h : 2 < boolKind g) :
    boolFirstOperand g < gates := by
  cases g with
  | input _ => simp [boolKind] at h
  | constant b => cases b <;> simp [boolKind] at h
  | negate i => exact i.isLt
  | conj i _ => exact i.isLt
  | disj i _ => exact i.isLt
  | exclusiveOr i _ => exact i.isLt

theorem secondPreviousAddress_valid
    {inputs gates : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (h : 3 < boolKind g) :
    boolSecondOperand g < gates := by
  cases g with
  | input _ => simp [boolKind] at h
  | constant b => cases b <;> simp [boolKind] at h
  | negate _ => simp [boolKind] at h
  | conj _ j => exact j.isLt
  | disj _ j => exact j.isLt
  | exclusiveOr _ j => exact j.isLt

theorem sourcePrev0Wire_numeric
    {inputs gates wires : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (previous : Fin gates → Fin wires)
    (zero : Fin wires) :
    sourcePrev0Wire g previous zero =
      if h : 2 < boolKind g then
        previous ⟨boolFirstOperand g,
          firstPreviousAddress_valid g h⟩
      else zero := by
  cases g with
  | input _ => simp [sourcePrev0Wire, boolKind]
  | constant b =>
      cases b <;>
        simp [sourcePrev0Wire, boolKind]
  | negate i =>
      simp [sourcePrev0Wire, boolKind,
        boolFirstOperand]
  | conj i j =>
      simp [sourcePrev0Wire, boolKind,
        boolFirstOperand]
  | disj i j =>
      simp [sourcePrev0Wire, boolKind,
        boolFirstOperand]
  | exclusiveOr i j =>
      simp [sourcePrev0Wire, boolKind,
        boolFirstOperand]

theorem sourcePrev1Wire_numeric
    {inputs gates wires : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (previous : Fin gates → Fin wires)
    (zero : Fin wires) :
    sourcePrev1Wire g previous zero =
      if h : 3 < boolKind g then
        previous ⟨boolSecondOperand g,
          secondPreviousAddress_valid g h⟩
      else zero := by
  cases g with
  | input _ => simp [sourcePrev1Wire, boolKind]
  | constant b =>
      cases b <;>
        simp [sourcePrev1Wire, boolKind]
  | negate _ => simp [sourcePrev1Wire, boolKind]
  | conj i j =>
      simp [sourcePrev1Wire, boolKind,
        boolSecondOperand]
  | disj i j =>
      simp [sourcePrev1Wire, boolKind,
        boolSecondOperand]
  | exclusiveOr i j =>
      simp [sourcePrev1Wire, boolKind,
        boolSecondOperand]

def prepareBoolBlockPrev0 : Com :=
  preparePreviousRole "block.prev0"
    "source.arg0" 2

def prepareBoolBlockPrev1 : Com :=
  preparePreviousRole "block.prev1"
    "source.arg1" 3

theorem prepareBoolBlockPrev0_spec
    {inputs gates wires B : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (previous : Fin gates → Fin wires)
    (zero : Fin wires)
    (hB : 7 < B)
    (hgates : gates < B)
    (hwires : wires < B) :
    Spec B
      (fun σ =>
        σ.vars "source.kind" = boolKind g ∧
        σ.vars "source.arg0" = boolFirstOperand g ∧
        σ.vars "block.zero" = zero.val ∧
        σ.arrs "block.previousWire" =
          List.ofFn (fun i : Fin gates =>
            (previous i).val))
      prepareBoolBlockPrev0
      (fun σ τ =>
        τ.vars "block.prev0" =
          (sourcePrev0Wire g previous zero).val ∧
        τ.vars "source.kind" = boolKind g ∧
        τ.vars "block.zero" = zero.val ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      7 := by
  have hbase := preparePreviousRole_spec previous
    "block.prev0" "source.arg0" 2
    (boolKind g) (boolFirstOperand g) zero
    (by omega)
    ((boolKind_lt_seven g).trans (by omega))
    hgates hwires
    (firstPreviousAddress_valid g)
    (by decide) (by decide)
  simpa [prepareBoolBlockPrev0,
    sourcePrev0Wire_numeric, apply_dite]
    using hbase

theorem prepareBoolBlockPrev1_spec
    {inputs gates wires B : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (previous : Fin gates → Fin wires)
    (zero : Fin wires)
    (hB : 7 < B)
    (hgates : gates < B)
    (hwires : wires < B) :
    Spec B
      (fun σ =>
        σ.vars "source.kind" = boolKind g ∧
        σ.vars "source.arg1" = boolSecondOperand g ∧
        σ.vars "block.zero" = zero.val ∧
        σ.arrs "block.previousWire" =
          List.ofFn (fun i : Fin gates =>
            (previous i).val))
      prepareBoolBlockPrev1
      (fun σ τ =>
        τ.vars "block.prev1" =
          (sourcePrev1Wire g previous zero).val ∧
        τ.vars "source.kind" = boolKind g ∧
        τ.vars "block.zero" = zero.val ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      7 := by
  have hbase := preparePreviousRole_spec previous
    "block.prev1" "source.arg1" 3
    (boolKind g) (boolSecondOperand g) zero
    (by omega)
    ((boolKind_lt_seven g).trans (by omega))
    hgates hwires
    (secondPreviousAddress_valid g)
    (by decide) (by decide)
  simpa [prepareBoolBlockPrev1,
    sourcePrev1Wire_numeric, apply_dite]
    using hbase

end StrongSpernerBoolBlockPreviousCanonicalRAM
end FairDivision.FE.Hardness
