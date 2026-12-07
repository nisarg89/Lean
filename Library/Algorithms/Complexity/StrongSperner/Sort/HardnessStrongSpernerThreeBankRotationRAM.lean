import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRAMArrayBankRename
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperPreliminaryPhysicalRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerBaseSeparateBankRAM
import Mathlib.Tactic

/-!
# Three physical descriptor capacities for the paper source

The free/PURIFY base table, corrected preliminary table, and
sorter-extended table have different exact gate counts. Their
physical arrays are respectively `root.*`, `base.*`, and `source.*`.
The first two-stage command is renamed so that its original short
`base.*` bank becomes `root.*` and its output `source.*` bank becomes
`base.*`. The final `source.*` bank is then available for a costed
prefix copy and sorter append.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerThreeBankRotationRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open RAMArrayBankRename
open StrongSpernerPaperPreliminaryPhysicalRAM
open StrongSpernerBaseSeparateBankRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

private def rotateColumn
    (source base root : String) : String ≃ String :=
  (Equiv.swap base root).trans
    (Equiv.swap source base)

/-- Two disjoint six-column rotations; scalars and all other arrays
retain their names. -/
def threeBankRotation : String ≃ String :=
  (((((rotateColumn "source.tag0"
    "base.tag0" "root.tag0").trans
    (rotateColumn "source.tag1"
      "base.tag1" "root.tag1")).trans
    (rotateColumn "source.arity"
      "base.arity" "root.arity")).trans
    (rotateColumn "source.first"
      "base.first" "root.first")).trans
    (rotateColumn "source.second"
      "base.second" "root.second")).trans
    (rotateColumn "source.third"
      "base.third" "root.third")

@[simp] theorem rotate_source_tag0 :
    threeBankRotation "source.tag0" =
      "base.tag0" := by decide
@[simp] theorem rotate_source_tag1 :
    threeBankRotation "source.tag1" =
      "base.tag1" := by decide
@[simp] theorem rotate_source_arity :
    threeBankRotation "source.arity" =
      "base.arity" := by decide
@[simp] theorem rotate_source_first :
    threeBankRotation "source.first" =
      "base.first" := by decide
@[simp] theorem rotate_source_second :
    threeBankRotation "source.second" =
      "base.second" := by decide
@[simp] theorem rotate_source_third :
    threeBankRotation "source.third" =
      "base.third" := by decide

@[simp] theorem rotate_base_tag0 :
    threeBankRotation "base.tag0" =
      "root.tag0" := by decide
@[simp] theorem rotate_base_tag1 :
    threeBankRotation "base.tag1" =
      "root.tag1" := by decide
@[simp] theorem rotate_base_arity :
    threeBankRotation "base.arity" =
      "root.arity" := by decide
@[simp] theorem rotate_base_first :
    threeBankRotation "base.first" =
      "root.first" := by decide
@[simp] theorem rotate_base_second :
    threeBankRotation "base.second" =
      "root.second" := by decide
@[simp] theorem rotate_base_third :
    threeBankRotation "base.third" =
      "root.third" := by decide

/-- The actual fixed preliminary command, with its two internal
length regimes assigned to `root.*` and `base.*`. -/
def producePaperPreliminaryRotated : Com :=
  renameCom threeBankRotation
    producePaperPreliminaryDescriptors

/-- The entire existing paper-specific preliminary specification
transports to the three-bank physical command, preserving its exact
cost. This proof object retains the fully expanded prepared-state
contract of the underlying theorem. -/
def producePaperPreliminaryRotated_certificate
    {N M gates q B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (hB : 9 < B)
    (hBaseGatesB :
      (11 + (N * M) * 2) +
        (N * M) * q < B)
    (hinputs : (q + 1) * (N * M) < B)
    (hgates :
      (q + 1) * C.correctedUnaryGates < B)
    (hwhole :
      ((12 + (N * M) * 2) +
        (N * M) * (q * 2)) +
      9 * ((q + 1) * C.correctedUnaryGates) +
      8 < B)
    (hwires :
      ((12 + (N * M) * 2) +
        (N * M) * (q * 2)) +
      ((q + 1) * C.correctedUnaryGates) * 9 < B)
    (houtputGates :
      ((11 + (N * M) * 2) +
        (N * M) * q) +
      ((q + 1) * C.correctedUnaryGates) * 9 < B) :=
  rename_spec threeBankRotation
    (producePaperPreliminaryDescriptors_spec
      C hM hB hBaseGatesB hinputs
      hgates hwhole hwires houtputGates)

/-- Its exact output descriptor predicate is the concrete intermediate
`base.*` bank, ready for the final sorter-prefix copy. -/
theorem rotatedPreliminaryArrays_iff
    {n G : ℕ} (D : PureCircuit n G) (σ : Env) :
    GateDescriptorArrays D
      (renameEnv threeBankRotation.symm σ) ↔
        BaseDescriptorArrays D σ := by
  rw [baseDescriptorArrays_iff]
  simp [GateDescriptorArrays, renameEnv,
    rotate_source_tag0, rotate_source_tag1,
    rotate_source_arity, rotate_source_first,
    rotate_source_second, rotate_source_third]

/-- The final sorter bank's six names are distinct from every array
written by the rotated preliminary command. This is the precise
capacity separation needed for the following copy stage. -/
theorem rotatedPreliminary_preserves_final_bank
    {B K : ℕ} {σ τ : Env}
    (h : Run B producePaperPreliminaryRotated
      σ τ K)
    (f : DescriptorField) :
    τ.arrs f.arrayName = σ.arrs f.arrayName := by
  cases f with
  | tag0 =>
      exact h.frame_arr "source.tag0" (by decide)
  | tag1 =>
      exact h.frame_arr "source.tag1" (by decide)
  | arity =>
      exact h.frame_arr "source.arity" (by decide)
  | first =>
      exact h.frame_arr "source.first" (by decide)
  | second =>
      exact h.frame_arr "source.second" (by decide)
  | third =>
      exact h.frame_arr "source.third" (by decide)

end StrongSpernerThreeBankRotationRAM
end FairDivision.FE.Hardness
