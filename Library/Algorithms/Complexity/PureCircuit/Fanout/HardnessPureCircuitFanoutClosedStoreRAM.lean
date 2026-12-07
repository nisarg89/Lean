import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRAMArrayBankRename
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorOverwriteRAM
import Mathlib.Tactic

/-!
# Physical closed fanout descriptor bank

The original raw descriptors remain in `source.*` while all expanded
rows are stored in a distinct, larger `closed.*` bank.  The existing
six-field store is transported through six fixed bank swaps, retaining
its exact cost and prefix theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutClosedStoreRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open RAMArrayBankRename
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM
open MarketTagArrayPrefix

def closedBankSwap : String ≃ String :=
  ((((((Equiv.swap "source.tag0" "closed.tag0").trans
    (Equiv.swap "source.tag1" "closed.tag1")).trans
    (Equiv.swap "source.arity" "closed.arity")).trans
    (Equiv.swap "source.first" "closed.first")).trans
    (Equiv.swap "source.second" "closed.second")).trans
    (Equiv.swap "source.third" "closed.third"))

def DescriptorField.closedArrayName : DescriptorField → String
  | .tag0 => "closed.tag0"
  | .tag1 => "closed.tag1"
  | .arity => "closed.arity"
  | .first => "closed.first"
  | .second => "closed.second"
  | .third => "closed.third"

/-- The native descriptor receiver uses the same closed-bank names. -/
abbrev _root_.FairDivision.FE.Hardness.StrongSpernerDescriptorCellStoreRAM.DescriptorField.closedArrayName
    (f : DescriptorField) : String :=
  FairDivision.FE.Hardness.PureCircuitFanoutClosedStoreRAM.DescriptorField.closedArrayName f

@[simp] theorem swap_descriptor_name (f : DescriptorField) :
    closedBankSwap f.arrayName = f.closedArrayName := by
  cases f <;> decide

def ClosedDescriptorPrefixes {n G : ℕ}
    (C : PureCircuit n G) (i : ℕ) (σ : Env) : Prop :=
  ∀ f : DescriptorField, PrefixFilled (f.table C)
    (σ.arrs f.closedArrayName) i

def ClosedDescriptorArrays {n G : ℕ}
    (C : PureCircuit n G) (σ : Env) : Prop :=
  ∀ f : DescriptorField, σ.arrs f.closedArrayName = f.table C

def storeClosedPreparedDescriptor : Com :=
  renameCom closedBankSwap storePreparedDescriptor

theorem closedPrefixes_iff {n G : ℕ}
    (C : PureCircuit n G) (i : ℕ) (σ : Env) :
    ClosedDescriptorPrefixes C i σ ↔
      DescriptorPrefixes C i (renameEnv closedBankSwap.symm σ) := by
  simp [ClosedDescriptorPrefixes, DescriptorPrefixes,
    renameEnv, swap_descriptor_name]

/-- One complete expanded row is stored with the existing exact
six-store program. The raw input bank stays available for later rows. -/
theorem storeClosedPreparedDescriptor_spec
    {n G B : ℕ} (C : PureCircuit n G) (i : Fin G)
    (hB : 3 < B) (hn : n < B) (hG : G < B) :
    Spec B
      (fun σ => σ.vars "source.gate.i" = i.val ∧
        DescriptorRegisters (C.gate i) σ ∧
        ClosedDescriptorPrefixes C i.val σ)
      storeClosedPreparedDescriptor
      (fun σ τ => ClosedDescriptorPrefixes C (i.val + 1) τ ∧
        τ.vars "source.gate.i" = i.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      18 := by
  have hRenamed := rename_spec closedBankSwap
    (storePreparedDescriptor_spec C i hB hn hG)
  simpa [storeClosedPreparedDescriptor, ClosedDescriptorPrefixes,
    DescriptorPrefixes, DescriptorRegisters, renameEnv,
    swap_descriptor_name] using hRenamed

/-- A full closed descriptor prefix is the exact expanded table. -/
theorem closedDescriptorPrefixes_finish {n G : ℕ}
    (C : PureCircuit n G) (σ : Env)
    (h : ClosedDescriptorPrefixes C G σ) :
    ClosedDescriptorArrays C σ := by
  intro f
  apply PrefixFilled.finish
  simpa [f.table_length] using h f

end PureCircuitFanoutClosedStoreRAM
end FairDivision.FE.Hardness
