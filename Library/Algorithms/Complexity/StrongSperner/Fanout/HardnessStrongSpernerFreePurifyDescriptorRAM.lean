import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerConstantPrefixRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerRootCycleTableRAM
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyDescriptorTableRAM
import Mathlib.Tactic

/-!
# Complete physical descriptor prefix for the paper's free roots

The fixed eleven-gate constant table, counted two-NOT root cycles,
and counted PURIFY chains together write every one of the six public
descriptor columns of `freePurifyCircuit`. This is the complete base
prefix required by the corrected Boolean-label producer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerFreePurifyDescriptorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerConstantPrefixRAM
open StrongSpernerRootCycleTableRAM
open StrongSpernerPurifyDescriptorTableRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

def emitFreePurifyDescriptors : Com :=
  .seq emitConstantPrefix
    (.seq emitAllRootCycles
      emitAllPurifyDescriptors)

theorem emitFreePurifyDescriptors_spec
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
        DescriptorPrefixes G 0 σ ∧
        σ.vars "base.unary.count" = N * M ∧
        σ.vars "base.stage.count" = q ∧
        σ.vars "base.wireStart" =
          12 + 2 * (N * M) ∧
        σ.vars "base.pairWidth" = q * 2)
      emitFreePurifyDescriptors
      (fun σ τ =>
        GateDescriptorArrays G τ ∧
        τ.vars "source.gate.i" =
          (11 + 2 * (N * M)) +
            q * (N * M) ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((32 * 11 + 2) +
        ((12 + 4 + 64 + 4 + 4 + 4) *
          (N * M) + 6) +
        ((12 + ((53 + 8 + 4) * q + 6) + 4 + 4) *
          (N * M) + 6)) := by
  dsimp
  intro σ ⟨hprefixσ, hcountσ,
    hstageCountσ, hstartσ, hwidthσ⟩
  let G := freePurifyCircuit N M q
  obtain ⟨υ, hrConstant, hprefixυ,
    htargetυ, hinυ, houtυ⟩ :=
    (emitConstantPrefix_spec N M q B
      hB hwires hgates) σ hprefixσ
  have hcountυ : υ.vars "base.unary.count" =
      N * M := by
    rw [hrConstant.frame_var "base.unary.count"
      (by decide)]
    exact hcountσ
  have hstageCountυ :
      υ.vars "base.stage.count" = q := by
    rw [hrConstant.frame_var "base.stage.count"
      (by decide)]
    exact hstageCountσ
  have hstartυ : υ.vars "base.wireStart" =
      12 + 2 * (N * M) := by
    rw [hrConstant.frame_var "base.wireStart"
      (by decide)]
    exact hstartσ
  have hwidthυ : υ.vars "base.pairWidth" =
      q * 2 := by
    rw [hrConstant.frame_var "base.pairWidth"
      (by decide)]
    exact hwidthσ
  obtain ⟨θ, hrRoots, hprefixθ,
    htargetθ, _, hinθ, houtθ⟩ :=
    (emitAllRootCycles_spec N M q B
      hB hn hstart hwidth hwires hgates
      hrowBounds)
      υ ⟨hcountυ, htargetυ,
          hprefixυ, hstartυ, hwidthυ⟩
  have hcountθ : θ.vars "base.unary.count" =
      N * M := by
    rw [hrRoots.frame_var "base.unary.count"
      (by decide)]
    exact hcountυ
  have hstageCountθ :
      θ.vars "base.stage.count" = q := by
    rw [hrRoots.frame_var "base.stage.count"
      (by decide)]
    exact hstageCountυ
  have hstartθ : θ.vars "base.wireStart" =
      12 + 2 * (N * M) := by
    rw [hrRoots.frame_var "base.wireStart"
      (by decide)]
    exact hstartυ
  have hwidthθ : θ.vars "base.pairWidth" =
      q * 2 := by
    rw [hrRoots.frame_var "base.pairWidth"
      (by decide)]
    exact hwidthυ
  obtain ⟨τ, hrPurify, harraysτ,
    htargetτ, _, hinτ, houtτ⟩ :=
    (emitAllPurifyDescriptors_spec N M q B
      hB hn hq hstart hwidth
      hwires hgates hrowBounds hstageBounds)
      θ ⟨hcountθ, hstageCountθ,
        htargetθ, hprefixθ,
        hstartθ, hwidthθ⟩
  exact ⟨τ,
    by simpa [emitFreePurifyDescriptors,
      Nat.add_assoc] using
        hrConstant.seq (hrRoots.seq hrPurify),
    harraysτ, htargetτ,
    by rw [hinτ, hinθ, hinυ],
    by rw [houtτ, houtθ, houtυ]⟩

end StrongSpernerFreePurifyDescriptorRAM
end FairDivision.FE.Hardness
