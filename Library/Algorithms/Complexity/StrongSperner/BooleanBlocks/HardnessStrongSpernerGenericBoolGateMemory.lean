import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolGateMemoryCore
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateLoadRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawDescriptorFinish
import Mathlib.Tactic

/-!
# Reusable numeric memory representation of a Boolean gate array

The public StrongSperner parser fills these three columns for its
original circuit. The paper's unary correction and parallel-copy
stages will fill the same representation for their larger Boolean
circuits, allowing one physical nine-gate macro producer to serve
every stage.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGenericBoolGateMemory

open Lax808846Proofs.Imp
open StrongSpernerRawGateArraysRAM
open StrongSpernerRawDescriptorFinish

theorem genericArrays_of_public_source
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (σ : Env)
    (h : RawSourceDescriptorArrays C σ) :
    GenericBoolGateArrays C.circuit σ := by
  rcases h with ⟨hk, ha0, ha1, _⟩
  exact ⟨hk, ha0, ha1⟩

theorem genericRegisters_of_public_source
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin gates) (σ : Env)
    (h : RawGateRegisters C i σ) :
    GenericBoolGateRegisters C.circuit i σ := h

end StrongSpernerGenericBoolGateMemory
end FairDivision.FE.Hardness
