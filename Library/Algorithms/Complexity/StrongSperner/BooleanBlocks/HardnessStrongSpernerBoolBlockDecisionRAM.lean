import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockLeafRAM
import Mathlib.Tactic

/-!
# Fixed kind/slot decision tree for a Boolean nine-gate block

The source Boolean gate contributes one of seven tags and the local
Pure-Circuit gate one of nine slots. A closed finite decision tree
selects the NOT/NOR form and its wire roles, then executes the proven
six-field leaf. The compiled command is independent of the source
circuit and all numerical dimensions.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockDecisionRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBoolBlockLeafRAM

structure BlockLeaf where
  nor : Bool
  source : WireRole
  second : WireRole
  deriving DecidableEq

/-- The first input wire of each local slot. Input, previous gate,
constant, and local output addresses are held in the named registers
from the surrounding Boolean-block pass. -/
def firstRole (kind slot : ℕ) : WireRole :=
  if slot = 0 then
    if kind = 0 then .input
    else if kind = 1 then .one
    else if kind = 2 then .zero
    else .prev0
  else if slot = 1 then .out0
  else if slot = 2 then
    if 4 ≤ kind then .prev1 else .out1
  else if slot = 3 then .out2
  else if slot = 4 then
    if 4 ≤ kind then .out1 else .out3
  else if slot = 5 then
    if kind = 4 then .out3
    else if kind = 6 then .out1
    else .out4
  else if slot = 6 then
    if kind = 4 then .out4
    else if kind = 6 then .out3
    else .out5
  else if slot = 7 then
    if kind = 6 then .out5 else .out6
  else .out7

def isNorSlot (kind slot : ℕ) : Bool :=
  decide ((kind = 4 ∧ slot = 6) ∨
    (kind = 5 ∧ slot = 4) ∨
    (kind = 6 ∧ 4 ≤ slot ∧ slot ≤ 7))

def secondRole (kind slot : ℕ) : WireRole :=
  if kind = 4 ∧ slot = 6 then .out5
  else if kind = 5 ∧ slot = 4 then .out3
  else if kind = 6 ∧ slot = 4 then .out3
  else if kind = 6 ∧ (slot = 5 ∨ slot = 6) then .out4
  else if kind = 6 ∧ slot = 7 then .out6
  else .out0

def blockLeaf (kind slot : ℕ) : BlockLeaf :=
  ⟨isNorSlot kind slot,
    firstRole kind slot,
    secondRole kind slot⟩

inductive TestRegister where
  | kind | slot
  deriving DecidableEq

def TestRegister.name : TestRegister → String
  | .kind => "source.kind"
  | .slot => "block.slot"

inductive BlockDecision where
  | leaf (result : BlockLeaf)
  | test (r : TestRegister) (code : Fin 9)
      (yes no : BlockDecision)

def BlockDecision.value (σ : Env) :
    BlockDecision → BlockLeaf
  | .leaf result => result
  | .test r code yes no =>
      if σ.vars r.name = code.val then
        yes.value σ else no.value σ

def BlockDecision.compile : BlockDecision → Com
  | .leaf result =>
      emitBoolBlockLeaf result.nor
        result.source result.second
  | .test r code yes no =>
      .ite (.eq (.var r.name) (.lit code.val))
        yes.compile no.compile

def BlockDecision.height : BlockDecision → ℕ
  | .leaf _ => 0
  | .test _ _ yes no =>
      1 + max yes.height no.height

/-- All six descriptor registers agree with the branch selected in
the original state. -/
def BlockDecision.Result
    (σ τ : Env) (result : BlockLeaf) : Prop :=
  τ.vars "gate.bit0" = 0 ∧
  τ.vars "gate.bit1" =
    (if result.nor then 1 else 0) ∧
  τ.vars "gate.arity" =
    (if result.nor then 3 else 2) ∧
  τ.vars "gate.u" = result.source.value σ ∧
  τ.vars "gate.v" =
    (if result.nor then result.second.value σ else σ.vars "block.out") ∧
  τ.vars "gate.w" =
    (if result.nor then σ.vars "block.out" else 0)

/-- Every branch has a source proof of its exact six-field result and
a constant instruction bound. -/
theorem BlockDecision.compile_run
    (B : ℕ) (hB : 9 < B)
    (d : BlockDecision) (σ : Env)
    (hkind : σ.vars "source.kind" < B)
    (hslot : σ.vars "block.slot" < B)
    (hroles : ∀ r : WireRole, r.value σ < B)
    (hout : σ.vars "block.out" < B) :
    ∃ τ, Run B d.compile σ τ
        (4 * d.height + 12) ∧
      BlockDecision.Result σ τ (d.value σ) ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  induction d with
  | leaf result =>
      obtain ⟨τ, hr, h0, h1, ha,
        hu, hv, hw, harr, hin, houtτ⟩ :=
        emitBoolBlockLeaf_run B (by omega)
          result.nor result.source result.second
          σ (hroles result.source) hout
          (hroles result.second)
      exact ⟨τ, by simpa [BlockDecision.compile,
        BlockDecision.height] using hr,
        ⟨h0, h1, ha, hu, hv, hw⟩,
        harr, hin, houtτ⟩
  | test r code yes no ihyes ihno =>
      have hreg : σ.vars r.name < B := by
        cases r with
        | kind => simpa only [TestRegister.name] using hkind
        | slot => simpa only [TestRegister.name] using hslot
      have er : (Expr.var r.name).evalB B σ =
          some (σ.vars r.name) :=
        evalB_var (B := B) (σ := σ)
          (x := r.name) hreg
      have ec : (Expr.lit code.val).evalB B σ =
          some code.val :=
        evalB_lit (by omega)
      have econd := evalB_condEq er ec
      by_cases heq : σ.vars r.name = code.val
      · have etrue :
            (Cond.eq (.var r.name) (.lit code.val)).evalB B σ = some true := by
          simpa [heq] using econd
        obtain ⟨τ, hr, hresult,
          harr, hin, houtτ⟩ := ihyes
        refine ⟨τ, ?_, ?_, harr, hin, houtτ⟩
        · have hcost :
            1 + (Cond.eq (.var r.name)
                (.lit code.val)).size +
              (4 * yes.height + 12) ≤
                4 * (BlockDecision.test r code yes no).height + 12 := by
            have hsize :
                (Cond.eq (.var r.name)
                  (.lit code.val)).size = 3 := rfl
            rw [hsize]
            simp only [BlockDecision.height]
            omega
          exact (Run.ite_true etrue hr).mono hcost
        · simpa [BlockDecision.value, heq]
            using hresult
      · have efalse :
            (Cond.eq (.var r.name) (.lit code.val)).evalB B σ = some false := by
          simpa [heq] using econd
        obtain ⟨τ, hr, hresult,
          harr, hin, houtτ⟩ := ihno
        refine ⟨τ, ?_, ?_, harr, hin, houtτ⟩
        · have hcost :
            1 + (Cond.eq (.var r.name)
                (.lit code.val)).size +
              (4 * no.height + 12) ≤
                4 * (BlockDecision.test r code yes no).height + 12 := by
            have hsize :
                (Cond.eq (.var r.name)
                  (.lit code.val)).size = 3 := rfl
            rw [hsize]
            simp only [BlockDecision.height]
            omega
          exact (Run.ite_false efalse hr).mono hcost
        · simpa [BlockDecision.value, heq]
            using hresult

/-- Eight tests select one of the nine local slots. -/
def slotsFor (kind : ℕ) : BlockDecision :=
  .test .slot 0 (.leaf (blockLeaf kind 0))
    (.test .slot 1 (.leaf (blockLeaf kind 1))
      (.test .slot 2 (.leaf (blockLeaf kind 2))
        (.test .slot 3 (.leaf (blockLeaf kind 3))
          (.test .slot 4 (.leaf (blockLeaf kind 4))
            (.test .slot 5 (.leaf (blockLeaf kind 5))
              (.test .slot 6 (.leaf (blockLeaf kind 6))
                (.test .slot 7 (.leaf (blockLeaf kind 7))
                  (.leaf (blockLeaf kind 8)))))))))

/-- Six tests select one of the seven source gate kinds. -/
def boolBlockDecision : BlockDecision :=
  .test .kind 0 (slotsFor 0)
    (.test .kind 1 (slotsFor 1)
      (.test .kind 2 (slotsFor 2)
        (.test .kind 3 (slotsFor 3)
          (.test .kind 4 (slotsFor 4)
            (.test .kind 5 (slotsFor 5)
              (slotsFor 6))))))

theorem boolBlockDecision_value
    (σ : Env)
    (hkind : σ.vars "source.kind" < 7)
    (hslot : σ.vars "block.slot" < 9) :
    boolBlockDecision.value σ =
      blockLeaf (σ.vars "source.kind")
        (σ.vars "block.slot") := by
  interval_cases h : σ.vars "source.kind" <;>
    interval_cases j : σ.vars "block.slot" <;>
    simp_all [boolBlockDecision, slotsFor,
      BlockDecision.value, TestRegister.name]

end StrongSpernerBoolBlockDecisionRAM
end FairDivision.FE.Hardness
