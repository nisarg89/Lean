import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerBaseScalarSetupRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerThreeBankRotationRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalArrayCapacities
import Mathlib.Tactic

/-!
# Exact short physical free/PURIFY root bank

The existing three-bank rotation assigns the short free/PURIFY table
to `root.*`, the longer preliminary table to `base.*`, and the final
sorter table to `source.*`. This module initializes the short bank and
transports its existing costed producer through that rotation. Source
only; uncompiled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPhysicalRootBankRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBaseScalarSetupRAM
open StrongSpernerBaseSeparateBankRAM
open StrongSpernerThreeBankRotationRAM
open StrongSpernerDescriptorCellStoreRAM
open MarketTagArrayPrefix
open RAMArrayBankRename

private def rootGates (N M q : ℕ) : ℕ :=
  (11 + (N * M) * 2) + (N * M) * q

/-- Exact six-column short capacity in physical `root.*` arrays. -/
def RootBankLengths (N M q : ℕ) (σ : Env) : Prop :=
  (σ.arrs "root.tag0").length = rootGates N M q ∧
  (σ.arrs "root.tag1").length = rootGates N M q ∧
  (σ.arrs "root.arity").length = rootGates N M q ∧
  (σ.arrs "root.first").length = rootGates N M q ∧
  (σ.arrs "root.second").length = rootGates N M q ∧
  (σ.arrs "root.third").length = rootGates N M q

theorem initialRootBankLengths
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (bits : List ℕ) :
    RootBankLengths N M q
      (initEnv
        (StrongSpernerPhysicalArrayCapacities.physicalArrayCapacity
          C q) bits) :=
  StrongSpernerPhysicalArrayCapacities.initial_root_bank_lengths
    C q bits

/-- The exact precondition of the rotated free/PURIFY producer is a
zero prefix in the six short `root.*` columns. -/
private theorem rootPrefix_zero_of_lengths
    (N M q : ℕ) (σ : Env)
    (h : RootBankLengths N M q σ) :
    DescriptorPrefixes
      (freePurifyCircuit N M q) 0
      (renameEnv baseBankSwap.symm
        (renameEnv threeBankRotation.symm σ)) := by
  rcases h with ⟨h0, h1, ha, hu, hv, hw⟩
  intro f
  cases f
  all_goals
    apply PrefixFilled.zero
    simp_all [DescriptorField.arrayName, DescriptorField.table_length, renameEnv, rootGates]

/-- The physical root bank is the old base table through the inverse
three-bank view used by the final preliminary producer. -/
def RootDescriptorArrays
    {n G : ℕ} (base : PureCircuit n G)
    (σ : Env) : Prop :=
  BaseDescriptorArrays base
    (renameEnv threeBankRotation.symm σ)

def emitFreePurifyRootBank : Com :=
  renameCom threeBankRotation
    emitFreePurifyBaseBank

private theorem renameCom_wvars (e : String ≃ String) (c : Com) :
    (renameCom e c).wvars = c.wvars := by
  induction c <;> simp_all [renameCom, Com.wvars]

/-- The rotated physical root producer has exactly the old cost and
preserves all scalar and tape semantics. -/
def emitFreePurifyRootBank_certificate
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
          2 * t.val + 1 < B) :=
  rename_spec threeBankRotation
    (emitFreePurifyBaseBank_spec
      N M q B hB hn hq hstart hwidth
      hwires hgates hrowBounds hstageBounds)

/-- Fixed public setup followed by the exact rotated root table. -/
def setupAndProduceFreePurifyRoot : Com :=
  .seq setupBaseBankScalars
    emitFreePurifyRootBank

structure RootBankWordBounds (N M q B : ℕ) : Prop where
  wordTwelve : 12 < B
  nm : N * M < B
  qBound : q < B
  twiceNM : 2 * (N * M) < B
  rootStart : 12 + 2 * (N * M) < B
  twiceQ : 2 * q < B
  baseWires :
    ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) < B
  rootGates :
    ((11 + (N * M) * 2) +
      (N * M) * q) < B
  rows : ∀ u : Fin (N * M),
    (q * 2) * u.val < B ∧
    (12 + 2 * (N * M)) +
      (q * 2) * u.val < B
  stages : ∀ (u : Fin (N * M))
      (t : Fin q),
    2 * t.val < B ∧
    ((12 + 2 * (N * M)) +
      (q * 2) * u.val) +
        2 * t.val < B ∧
    ((12 + 2 * (N * M)) +
      (q * 2) * u.val) +
        2 * t.val + 1 < B

/-- The physical short root result is ready for the existing
three-bank preliminary constructor. -/
theorem setupAndProduceFreePurifyRoot_spec
    (N M q B : ℕ)
    (h : RootBankWordBounds N M q B) :
    Spec B
      (fun σ =>
        σ.vars "paper.nm" = N * M ∧
        σ.vars "paper.q" = q ∧
        RootBankLengths N M q σ)
      setupAndProduceFreePurifyRoot
      (fun σ τ =>
        RootDescriptorArrays
          (freePurifyCircuit N M q) τ ∧
        τ.vars "purify.q" = q ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (16 +
        ((32 * 11 + 2) +
          ((12 + 4 + 64 + 4 + 4 + 4) *
            (N * M) + 6) +
          ((12 + ((53 + 8 + 4) * q + 6) +
            4 + 4) * (N * M) + 6))) := by
  intro σ ⟨hNMσ, hqσ, hLengthsσ⟩
  obtain ⟨υ, rSetup, hCountυ,
    hStageυ, hStartυ, hWidthυ,
    hPurifyυ⟩ :=
    (setupBaseBankScalars_spec
      B N M q h.wordTwelve h.nm
      h.qBound h.twiceNM h.rootStart
      h.twiceQ) σ ⟨hNMσ, hqσ⟩
  have hLengthsυ : RootBankLengths N M q υ := by
    dsimp [RootBankLengths] at hLengthsσ ⊢
    rcases hLengthsσ with
      ⟨h0, h1, ha, hu, hv, hw⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rSetup.frame_arr "root.tag0"
        (by decide)]; exact h0
    · rw [rSetup.frame_arr "root.tag1"
        (by decide)]; exact h1
    · rw [rSetup.frame_arr "root.arity"
        (by decide)]; exact ha
    · rw [rSetup.frame_arr "root.first"
        (by decide)]; exact hu
    · rw [rSetup.frame_arr "root.second"
        (by decide)]; exact hv
    · rw [rSetup.frame_arr "root.third"
        (by decide)]; exact hw
  obtain ⟨τ, rRoot, hRootτ,
    _, hinRoot, houtRoot⟩ :=
    (emitFreePurifyRootBank_certificate
      N M q B h.wordTwelve h.nm
      h.qBound h.rootStart (by simpa only [Nat.mul_comm q 2] using h.twiceQ)
      h.baseWires h.rootGates
      h.rows h.stages)
      υ (by
        change DescriptorPrefixes
            (freePurifyCircuit N M q) 0
            (renameEnv baseBankSwap.symm
              (renameEnv threeBankRotation.symm υ)) ∧
          υ.vars "base.unary.count" = N * M ∧
          υ.vars "base.stage.count" = q ∧
          υ.vars "base.wireStart" =
            12 + 2 * (N * M) ∧
          υ.vars "base.pairWidth" = q * 2
        exact ⟨rootPrefix_zero_of_lengths
            N M q υ hLengthsυ,
          hCountυ, hStageυ, hStartυ,
          by simpa only [Nat.mul_comm q 2] using hWidthυ⟩)
  have hFrame : "purify.q" ∉ emitFreePurifyRootBank.wvars := by
    rw [emitFreePurifyRootBank, renameCom_wvars, emitFreePurifyBaseBank, renameCom_wvars]
    decide
  have hPurifyτ : τ.vars "purify.q" = q :=
    (rRoot.frame_var "purify.q" hFrame).trans hPurifyυ
  have hinRootPhysical : τ.inp = υ.inp := by simpa only [renameEnv] using hinRoot
  have houtRootPhysical : τ.out = υ.out := by simpa only [renameEnv] using houtRoot
  have hinSetup : υ.inp = σ.inp := rSetup.frame_inp (by decide)
  have houtSetup : υ.out = σ.out := rSetup.out_eq (by decide)
  exact ⟨τ, rSetup.seq rRoot, hRootτ, hPurifyτ,
    hinRootPhysical.trans hinSetup, houtRootPhysical.trans houtSetup⟩

end StrongSpernerPhysicalRootBankRAM
end FairDivision.FE.Hardness
