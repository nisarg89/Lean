import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerRootCycleDescriptorStepRAM
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerFreePurifyNumericDescriptors
import Mathlib.Tactic

/-!
# Two physical NOT records for one free unary root

Each unary input contributes the two opposite edges of a free-root
cycle. The fixed command emits both records in order and advances the
global descriptor cursor between them.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRootCyclePairRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRootCycleDescriptorStepRAM
open StrongSpernerFreePurifyNumericDescriptors
open StrongSpernerDescriptorCellStoreRAM

/-- The old-gate injection preserves its ordinal. -/
theorem purifyChainGateCode_old_numeric
    (baseGates N M q : ℕ)
    (g : Fin baseGates) :
    (purifyChainGateCode baseGates N M q
      (.inl g)).val = g.val := by
  simp [purifyChainGateCode,
    finSumFinEquiv_apply_left]

theorem rootCycleGateIndex_numeric
    {N M q : ℕ} (i : Fin N × Fin M)
    (side : Bool) :
    (purifyChainGateCode
      (11 + (N * M) * 2) N M q
      (.inl (freeRootGateCode N M
        (.inr (i, side))))).val =
      11 + 2 * (finProdFinEquiv i).val +
        (if side then 1 else 0) := by
  rw [purifyChainGateCode_old_numeric,
    freeRootGateCode_cycle_numeric]

def emitRootCyclePair : Com :=
  .seq (emitRootCycleDescriptor false)
    (.seq
      (.assign "source.gate.i"
        (.add (.var "source.gate.i") (.lit 1)))
      (emitRootCycleDescriptor true))

theorem emitRootCyclePair_spec
    {N M q B : ℕ}
    (i : Fin N × Fin M)
    (hB : 3 < B)
    (hwires : ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) < B)
    (hgates : ((11 + (N * M) * 2) +
      (N * M) * q) < B) :
    let G := freePurifyCircuit N M q
    let u := (finProdFinEquiv i).val
    Spec B
      (fun σ =>
        σ.vars "source.gate.i" = 11 + 2 * u ∧
        σ.vars "base.root" = 12 + 2 * u ∧
        σ.vars "base.companion" =
          12 + 2 * u + 1 ∧
        DescriptorPrefixes G (11 + 2 * u) σ)
      emitRootCyclePair
      (fun σ τ =>
        DescriptorPrefixes G (11 + 2 * (u + 1)) τ ∧
        τ.vars "source.gate.i" =
          11 + 2 * u + 1 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (30 + 4 + 30) := by
  dsimp
  intro σ ⟨htarget, hlow, hhigh, hprefix⟩
  let u := (finProdFinEquiv i).val
  let G := freePurifyCircuit N M q
  obtain ⟨υ, hrFirst, hprefixυ,
    htargetυ, hinυ, houtυ⟩ :=
    (emitRootCycleDescriptor_spec i false
      hB hwires hgates)
      σ ⟨by simpa [u,rootCycleGateIndex_numeric]
          using htarget,
        hlow, hhigh,
        by simpa [u,rootCycleGateIndex_numeric]
          using hprefix⟩
  have hnextB : 11 + 2 * u + 1 < B := by
    have hj := hgates
    have hu := (finProdFinEquiv i).isLt
    omega
  have etarget :
      (Expr.var "source.gate.i").evalB B υ =
        some (11 + 2 * u) := by
    simpa [u,htargetυ, rootCycleGateIndex_numeric]
      using (evalB_var (B := B) (σ := υ)
        (x := "source.gate.i")
        (by simpa [u,htargetυ,
          rootCycleGateIndex_numeric]
          using (by omega : 11 + 2 * u < B)))
  have eone : (Expr.lit 1).evalB B υ =
      some 1 := evalB_lit (by omega)
  have enext :
      (Expr.add (.var "source.gate.i")
        (.lit 1)).evalB B υ =
          some (11 + 2 * u + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) etarget eone
        (by simpa only [htargetυ,
          rootCycleGateIndex_numeric,
          Bop.apply_add] using hnextB))
  let θ := υ.setVar "source.gate.i"
    (11 + 2 * u + 1)
  have hrCursor : Run B
      (.assign "source.gate.i"
        (.add (.var "source.gate.i") (.lit 1)))
      υ θ 4 := by
    simpa [θ, Expr.size] using Run.assign enext
  have hlowθ : θ.vars "base.root" =
      12 + 2 * u := by
    rw [hrCursor.frame_var "base.root"
      (by decide),
      hrFirst.frame_var "base.root"
        (by decide)]
    exact hlow
  have hhighθ : θ.vars "base.companion" =
      12 + 2 * u + 1 := by
    rw [hrCursor.frame_var "base.companion"
      (by decide),
      hrFirst.frame_var "base.companion"
        (by decide)]
    exact hhigh
  have hprefixθ : DescriptorPrefixes G
      (11 + 2 * u + 1) θ := by
    simpa [θ, u, DescriptorPrefixes,
      rootCycleGateIndex_numeric] using
      hprefixυ
  obtain ⟨τ, hrSecond, hprefixτ,
    htargetτ, hinτ, houtτ⟩ :=
    (emitRootCycleDescriptor_spec i true
      hB hwires hgates)
      θ ⟨by simp [θ,u,
          rootCycleGateIndex_numeric],
        hlowθ, hhighθ,
        by simpa [u,rootCycleGateIndex_numeric]
          using hprefixθ⟩
  refine ⟨τ,
    by simpa [emitRootCyclePair] using
      hrFirst.seq (hrCursor.seq hrSecond),
    ?_, ?_, ?_, ?_⟩
  · simpa [G,u,rootCycleGateIndex_numeric,Nat.mul_add,Nat.add_assoc] using hprefixτ
  · simpa [u,rootCycleGateIndex_numeric]
      using htargetτ
  · rw [hinτ]
    simpa [θ, hinυ]
  · rw [houtτ]
    simpa [θ, houtυ]

end StrongSpernerRootCyclePairRAM
end FairDivision.FE.Hardness
