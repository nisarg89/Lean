import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyDescriptorRegistersRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Mathlib.Tactic

/-!
# One physical PURIFY-chain gate descriptor

The fixed address calculator and fixed tag writer feed the common six
array stores. The resulting prefix is the exact gate of
`freePurifyCircuit`; no typed circuit is inspected by the RAM program.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyDescriptorStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerFreePurifyNumericDescriptors
open StrongSpernerPurifyStageAddressRAM
open StrongSpernerPurifyDescriptorRegistersRAM
open StrongSpernerDescriptorCellStoreRAM

/-- Fixed physical command for one PURIFY gate at the current row and
stage. -/
def emitPurifyChainDescriptor : Com :=
  .seq preparePurifyStageAddresses
    (.seq preparePurifyDescriptorRegisters
      storePreparedDescriptor)

theorem emitPurifyChainDescriptor_spec
    {N M q B : ℕ}
    (i : Fin N × Fin M) (t : Fin q)
    (hB : 3 < B)
    (hwires : ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) < B)
    (hgates : ((11 + (N * M) * 2) +
      (N * M) * q) < B)
    (hrow : (12 + (N * M) * 2) +
      (q * 2) * (finProdFinEquiv i).val < B)
    (hstage : t.val < B)
    (hdouble : 2 * t.val < B)
    (hleaf : ((12 + (N * M) * 2) +
      (q * 2) * (finProdFinEquiv i).val) +
      2 * t.val < B)
    (hnext : ((12 + (N * M) * 2) +
      (q * 2) * (finProdFinEquiv i).val) +
      2 * t.val + 1 < B) :
    let G := freePurifyCircuit N M q
    let j := purifyChainGateCode
      (11 + (N * M) * 2) N M q (.inr (i, t))
    Spec B
      (fun σ =>
        σ.vars "source.gate.i" = j.val ∧
        σ.vars "base.row" =
          (12 + (N * M) * 2) +
            (q * 2) * (finProdFinEquiv i).val ∧
        σ.vars "base.root" =
          12 + 2 * (finProdFinEquiv i).val ∧
        σ.vars "base.stage" = t.val ∧
        DescriptorPrefixes G j.val σ)
      emitPurifyChainDescriptor
      (fun σ τ =>
        DescriptorPrefixes G (j.val + 1) τ ∧
        τ.vars "source.gate.i" = j.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (25 + 10 + 18) := by
  dsimp
  intro σ ⟨htarget, hrowσ, hrootσ,
    hstageσ, hprefix⟩
  let G := freePurifyCircuit N M q
  let j := purifyChainGateCode
    (11 + (N * M) * 2) N M q (.inr (i, t))
  let row := (12 + (N * M) * 2) +
    (q * 2) * (finProdFinEquiv i).val
  let root := 12 + 2 * (finProdFinEquiv i).val
  have hrootB : root < B := by
    dsimp [root]
    have hu := (finProdFinEquiv i).isLt
    omega
  have hpositive : 0 < t.val →
      row + 2 * t.val - 1 < B := by
    intro ht
    dsimp [row]
    omega
  obtain ⟨υ, hrAddress, hleafυ, hnextυ,
    huυ, hrowυ, hrootυ, hstageυ,
    harrυ, hinυ, houtυ⟩ :=
    (preparePurifyStageAddresses_spec
      B row root t.val
      hrow hrootB hstage (by omega) hdouble
      hleaf hnext hpositive)
      σ ⟨hrowσ, hrootσ, hstageσ⟩
  have hinputAddress :
      (if t.val = 0 then root
       else row + 2 * t.val - 1) =
        purifyStageInputAddress N M q
          (finProdFinEquiv i).val t.val := by
    by_cases ht : t.val = 0 <;> simp [purifyStageInputAddress, root, row,ht] <;> omega
  have huNumeric : υ.vars "gate.u" =
      purifyStageInputAddress N M q
        (finProdFinEquiv i).val t.val := by
    rw [huυ, hinputAddress]
  have htargetυ : υ.vars "source.gate.i" =
      j.val := by
    rw [hrAddress.frame_var "source.gate.i"
      (by decide)]
    exact htarget
  have hprefixυ : DescriptorPrefixes G j.val υ := by
    simpa [DescriptorPrefixes, harrυ] using hprefix
  obtain ⟨θ, hrFields, hbit0θ,
    hbit1θ, harityθ, huθ, hvθ, hwθ,
    harrθ, hinθ, houtθ⟩ :=
    (preparePurifyDescriptorRegisters_spec
      B
      (purifyStageInputAddress N M q
        (finProdFinEquiv i).val t.val)
      (row + 2 * t.val)
      (row + 2 * t.val + 1)
      hB (by
        rw [← hinputAddress]
        by_cases ht : t.val = 0
        · simpa [ht] using hrootB
        · simpa [ht] using hpositive (Nat.pos_of_ne_zero ht))
      hleaf hnext)
      υ ⟨huNumeric, hleafυ, hnextυ⟩
  have htargetθ : θ.vars "source.gate.i" =
      j.val := by
    rw [hrFields.frame_var "source.gate.i"
      (by decide)]
    exact htargetυ
  have hprefixθ : DescriptorPrefixes G j.val θ := by
    simpa [DescriptorPrefixes, harrθ] using hprefixυ
  have hfields := freePurify_chain_fields i t
  have hready : DescriptorRegisters (G.gate j) θ := by
    intro f
    rcases hfields with ⟨h0, h1, ha, hu, hv, hw⟩
    cases f with
    | tag0 => simpa [DescriptorField.registerName,
        DescriptorField.value] using hbit0θ.trans h0.symm
    | tag1 => simpa [DescriptorField.registerName,
        DescriptorField.value] using hbit1θ.trans h1.symm
    | arity => simpa [DescriptorField.registerName,
        DescriptorField.value] using harityθ.trans ha.symm
    | first => simpa [DescriptorField.registerName,
        DescriptorField.value] using huθ.trans hu.symm
    | second => simpa [DescriptorField.registerName,
        DescriptorField.value, row] using hvθ.trans hv.symm
    | third => simpa [DescriptorField.registerName,
        DescriptorField.value, row] using hwθ.trans hw.symm
  obtain ⟨τ, hrStore, hprefixτ,
    htargetτ, hinτ, houtτ⟩ :=
    (storePreparedDescriptor_spec G j
      hB hwires hgates)
      θ ⟨htargetθ, hready, hprefixθ⟩
  exact ⟨τ,
    by simpa [emitPurifyChainDescriptor] using
      hrAddress.seq (hrFields.seq hrStore),
    hprefixτ, htargetτ,
    by rw [hinτ, hinθ, hinυ],
    by rw [houtτ, houtθ, houtυ]⟩

end StrongSpernerPurifyDescriptorStepRAM
end FairDivision.FE.Hardness
