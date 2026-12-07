import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRAMArrayBankRename
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerFreePurifyDescriptorRAM
import Mathlib.Tactic

/-!
# Free/PURIFY descriptors in a separate short bank

The free/PURIFY circuit has fewer gates than the final paper circuit.
IMP+ arrays cannot grow, so its exact gate table is first written to
`base.*` arrays of its own length. A subsequent fixed copy puts those
rows into the prefix of the full-length `source.*` arrays.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBaseSeparateBankRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open RAMArrayBankRename
open StrongSpernerFreePurifyDescriptorRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

/-- Each source descriptor column has a disjoint short base bank. -/
def baseBankSwap : String ≃ String :=
  ((((((Equiv.swap "source.tag0" "base.tag0").trans
    (Equiv.swap "source.tag1" "base.tag1")).trans
    (Equiv.swap "source.arity" "base.arity")).trans
    (Equiv.swap "source.first" "base.first")).trans
    (Equiv.swap "source.second" "base.second")).trans
    (Equiv.swap "source.third" "base.third"))

@[simp] theorem baseBankSwap_tag0 :
    baseBankSwap "source.tag0" = "base.tag0" := by
  decide
@[simp] theorem baseBankSwap_tag1 :
    baseBankSwap "source.tag1" = "base.tag1" := by
  decide
@[simp] theorem baseBankSwap_arity :
    baseBankSwap "source.arity" = "base.arity" := by
  decide
@[simp] theorem baseBankSwap_first :
    baseBankSwap "source.first" = "base.first" := by
  decide
@[simp] theorem baseBankSwap_second :
    baseBankSwap "source.second" = "base.second" := by
  decide
@[simp] theorem baseBankSwap_third :
    baseBankSwap "source.third" = "base.third" := by
  decide

/-- A fixed command that fills exactly the short free/PURIFY bank. -/
def emitFreePurifyBaseBank : Com :=
  renameCom baseBankSwap emitFreePurifyDescriptors

/-- `GateDescriptorArrays` in the transported view identifies each
physical `base.*` column with the exact base circuit column. -/
def BaseDescriptorArrays
    {n G : ℕ} (C : PureCircuit n G)
    (σ : Env) : Prop :=
  GateDescriptorArrays C
    (renameEnv baseBankSwap.symm σ)

/-- The transported predicate states exact values of all six
concrete short base arrays. -/
theorem baseDescriptorArrays_iff
    {n G : ℕ} (C : PureCircuit n G) (σ : Env) :
    BaseDescriptorArrays C σ ↔
      σ.arrs "base.tag0" = tag0Table C ∧
      σ.arrs "base.tag1" = tag1Table C ∧
      σ.arrs "base.arity" = arityTable C ∧
      σ.arrs "base.first" = firstAddressTable C ∧
      σ.arrs "base.second" = secondAddressTable C ∧
      σ.arrs "base.third" = thirdAddressTable C := by
  simp [BaseDescriptorArrays,
    GateDescriptorArrays, renameEnv,
    baseBankSwap_tag0, baseBankSwap_tag1,
    baseBankSwap_arity, baseBankSwap_first,
    baseBankSwap_second, baseBankSwap_third]

/-- The concrete free/PURIFY writer transported to the separate bank,
with the same explicit RAM cost and no added semantic premise. -/
theorem emitFreePurifyBaseBank_spec
    (N M q B : ℕ)
    (hB : 12 < B)
    (hn : N * M < B)
    (hq : q < B)
    (hstart : 12 + 2 * (N * M) < B)
    (hwidth : q * 2 < B)
    (hwires : ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) < B)
    (hgates : ((11 + (N * M) * 2) +
      (N * M) * q) < B)
    (hrowBounds : ∀ u : Fin (N * M),
      (q * 2) * u.val < B ∧
      (12 + 2 * (N * M)) +
        (q * 2) * u.val < B)
    (hstageBounds : ∀ (u : Fin (N * M))
      (t : Fin q),
      2 * t.val < B ∧
      ((12 + 2 * (N * M)) +
        (q * 2) * u.val) +
          2 * t.val < B ∧
      ((12 + 2 * (N * M)) +
        (q * 2) * u.val) +
          2 * t.val + 1 < B) :
    let G := freePurifyCircuit N M q
    Spec B
      (fun σ =>
        DescriptorPrefixes G 0
          (renameEnv baseBankSwap.symm σ) ∧
        (renameEnv baseBankSwap.symm σ).vars
          "base.unary.count" = N * M ∧
        (renameEnv baseBankSwap.symm σ).vars
          "base.stage.count" = q ∧
        (renameEnv baseBankSwap.symm σ).vars
          "base.wireStart" =
            12 + 2 * (N * M) ∧
        (renameEnv baseBankSwap.symm σ).vars
          "base.pairWidth" = q * 2)
      emitFreePurifyBaseBank
      (fun σ τ =>
        BaseDescriptorArrays G τ ∧
        (renameEnv baseBankSwap.symm τ).vars
          "source.gate.i" =
            (11 + 2 * (N * M)) +
              q * (N * M) ∧
        (renameEnv baseBankSwap.symm τ).inp =
          (renameEnv baseBankSwap.symm σ).inp ∧
        (renameEnv baseBankSwap.symm τ).out =
          (renameEnv baseBankSwap.symm σ).out)
      ((32 * 11 + 2) +
        ((12 + 4 + 64 + 4 + 4 + 4) *
          (N * M) + 6) +
        ((12 + ((53 + 8 + 4) * q + 6) + 4 + 4) *
          (N * M) + 6)) := by
  dsimp [emitFreePurifyBaseBank,
    BaseDescriptorArrays]
  exact rename_spec baseBankSwap
    (emitFreePurifyDescriptors_spec
      N M q B hB hn hq hstart hwidth
      hwires hgates hrowBounds hstageBounds)

end StrongSpernerBaseSeparateBankRAM
end FairDivision.FE.Hardness
