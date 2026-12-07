import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerRootCycleRegistersRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Mathlib.Tactic

/-!
# One physical free-root cycle descriptor

The two finite specializations use the same fixed six-column store.
Their typed target is the corresponding NOT gate in the first base
prefix of the StrongSperner paper source.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRootCycleDescriptorStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRootCycleRegistersRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

def emitRootCycleDescriptor (side : Bool) : Com :=
  .seq (prepareRootCycleRegisters side)
    storePreparedDescriptor

theorem emitRootCycleDescriptor_spec
    {N M q B : ℕ}
    (i : Fin N × Fin M) (side : Bool)
    (hB : 3 < B)
    (hwires : ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) < B)
    (hgates : ((11 + (N * M) * 2) +
      (N * M) * q) < B) :
    let G := freePurifyCircuit N M q
    let j := purifyChainGateCode
      (11 + (N * M) * 2) N M q
      (.inl (freeRootGateCode N M
        (.inr (i, side))))
    Spec B
      (fun σ =>
        σ.vars "source.gate.i" = j.val ∧
        σ.vars "base.root" =
          12 + 2 * (finProdFinEquiv i).val ∧
        σ.vars "base.companion" =
          12 + 2 * (finProdFinEquiv i).val + 1 ∧
        DescriptorPrefixes G j.val σ)
      (emitRootCycleDescriptor side)
      (fun σ τ =>
        DescriptorPrefixes G (j.val + 1) τ ∧
        τ.vars "source.gate.i" = j.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      30 := by
  dsimp
  intro σ ⟨htarget, hlowσ,
    hhighσ, hprefix⟩
  let G := freePurifyCircuit N M q
  let j := purifyChainGateCode
    (11 + (N * M) * 2) N M q
    (.inl (freeRootGateCode N M
      (.inr (i, side))))
  let low := 12 + 2 * (finProdFinEquiv i).val
  let high := low + 1
  have hlowB : low < B := by
    dsimp [low]
    have hj := hwires
    have hu := (finProdFinEquiv i).isLt
    omega
  have hhighB : high < B := by
    dsimp [high, low]
    have hj := hwires
    have hu := (finProdFinEquiv i).isLt
    omega
  obtain ⟨υ, hrPrep, hb0, hb1,
    ha, hu, hv, hw, harr, hin, hout⟩ :=
    prepareRootCycleRegisters_run B low high
      side hB hlowB hhighB σ hlowσ hhighσ
  have htargetυ : υ.vars "source.gate.i" =
      j.val := by
    rw [hrPrep.frame_var "source.gate.i"
      (by simp [prepareRootCycleRegisters,Com.wvars])]
    exact htarget
  have hprefixυ : DescriptorPrefixes G j.val υ := by
    simpa [DescriptorPrefixes, harr] using hprefix
  have hfields := rootCycleFields (q:=q) i side
  have hready : DescriptorRegisters (G.gate j) υ := by
    intro f
    rcases hfields with ⟨h0, h1, ha', hu', hv', hw'⟩
    cases f with
    | tag0 =>
        simpa [DescriptorField.registerName,
          DescriptorField.value] using
            hb0.trans h0.symm
    | tag1 =>
        simpa [DescriptorField.registerName,
          DescriptorField.value] using
            hb1.trans h1.symm
    | arity =>
        simpa [DescriptorField.registerName,
          DescriptorField.value] using
            ha.trans ha'.symm
    | first =>
        simpa [DescriptorField.registerName,
          DescriptorField.value, low, high]
          using hu.trans hu'.symm
    | second =>
        simpa [DescriptorField.registerName,
          DescriptorField.value, low, high]
          using hv.trans hv'.symm
    | third =>
        simpa [DescriptorField.registerName,
          DescriptorField.value] using
            hw.trans hw'.symm
  obtain ⟨τ, hrStore, hprefixτ,
    htargetτ, hinτ, houtτ⟩ :=
    (storePreparedDescriptor_spec G j
      hB hwires hgates)
      υ ⟨htargetυ, hready, hprefixυ⟩
  exact ⟨τ,
    by simpa [emitRootCycleDescriptor] using
      hrPrep.seq hrStore,
    hprefixτ, htargetτ,
    by rw [hinτ, hin],
    by rw [houtτ, hout]⟩

end StrongSpernerRootCycleDescriptorStepRAM
end FairDivision.FE.Hardness
