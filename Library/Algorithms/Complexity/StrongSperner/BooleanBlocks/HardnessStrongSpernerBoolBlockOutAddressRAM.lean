import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockDecisionCorrect
import Mathlib.Tactic

/-!
# Arithmetic current-output address of a Boolean nine-gate block

For source gate g and local slot s, the freshly allocated Pure-Circuit
wire is `base + 9*g + s`. The fixed assignment below computes the
current slot's address from a precomputed block base and the slot
cursor. Separate assignments prepare the nine named role registers.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockOutAddressRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def prepareCurrentBlockOutput : Com :=
  .assign "block.out"
    (.add (.var "block.base") (.var "block.slot"))

theorem prepareCurrentBlockOutput_spec
    (B base slot : ℕ)
    (hbase : base < B)
    (hslot : slot < B)
    (hsum : base + slot < B) :
    Spec B
      (fun σ =>
        σ.vars "block.base" = base ∧
        σ.vars "block.slot" = slot)
      prepareCurrentBlockOutput
      (fun σ τ =>
        τ.vars "block.out" = base + slot ∧
        τ.vars "block.base" = base ∧
        τ.vars "block.slot" = slot ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      4 := by
  intro σ ⟨hbaseσ, hslotσ⟩
  have eb : (Expr.var "block.base").evalB B σ =
      some base := by
    simpa [hbaseσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "block.base")
        (by simpa [hbaseσ] using hbase))
  have es : (Expr.var "block.slot").evalB B σ =
      some slot := by
    simpa [hslotσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "block.slot")
        (by simpa [hslotσ] using hslot))
  have eadd :
      (Expr.add (.var "block.base")
        (.var "block.slot")).evalB B σ =
        some (base + slot) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eb es
        (by simpa only [hbaseσ, hslotσ,
            Bop.apply_add] using hsum))
  let τ := σ.setVar "block.out" (base + slot)
  have hr : Run B prepareCurrentBlockOutput σ τ 4 := by
    simpa [prepareCurrentBlockOutput, τ,
      Expr.size] using Run.assign eadd
  exact ⟨τ, hr,
    by simp [τ],
    by simpa [τ] using hbaseσ,
    by simpa [τ] using hslotσ,
    by simp [τ], by simp [τ], by simp [τ]⟩

end StrongSpernerBoolBlockOutAddressRAM
end FairDivision.FE.Hardness
