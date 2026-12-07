import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM

/-!
# Numeric memory contracts for an arbitrary Boolean circuit

The gate producers and stores use these pure three-column contracts.
The public-source parser adapters remain in `GenericBoolGateMemory`.
Each declaration has one owner; the adapter module reexports this core.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGenericBoolGateMemory

open Lax808846Proofs.Imp
open StrongSpernerRawGateArraysRAM

def GenericBoolGateArrays
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (σ : Env) : Prop :=
  σ.arrs "raw.kind" =
    List.ofFn (fun i : Fin gates => boolKind (Q.gate i)) ∧
  σ.arrs "raw.arg0" =
    List.ofFn (fun i : Fin gates =>
      boolFirstOperand (Q.gate i)) ∧
  σ.arrs "raw.arg1" =
    List.ofFn (fun i : Fin gates =>
      boolSecondOperand (Q.gate i))

def GenericBoolGateRegisters
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (i : Fin gates) (σ : Env) : Prop :=
  σ.vars "raw.gate.i" = i.val ∧
  σ.vars "source.kind" = boolKind (Q.gate i) ∧
  σ.vars "source.arg0" =
    boolFirstOperand (Q.gate i) ∧
  σ.vars "source.arg1" =
    boolSecondOperand (Q.gate i)

end StrongSpernerGenericBoolGateMemory
end FairDivision.FE.Hardness
