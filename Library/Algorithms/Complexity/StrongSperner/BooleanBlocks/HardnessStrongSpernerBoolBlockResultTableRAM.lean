import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockResultStepRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed physical pass producing all earlier-result wire addresses

The parsed Boolean circuit is revisited once in gate-address order.
The same command fills the numeric result-wire table for every source
gate, with a linear RAM bound in the original gate count.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockResultTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerRawDescriptorFinish
open StrongSpernerBoolBlockResultAddressRAM
open StrongSpernerBoolBlockResultStepRAM
open StrongSpernerBoolResultSlotRAM
open MarketTagArrayPrefix

def ResultTableInvariant
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (baseWires : ℕ) (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  RawSourceDescriptorArrays C ρ ∧
  ρ.vars "raw.gate.i" ≤ gates ∧
  ρ.vars "raw.gate.count" = gates ∧
  ρ.vars "block.baseWires" = baseWires ∧
  PrefixFilled (previousWireWords C baseWires)
    (ρ.arrs "block.previousWire")
      (ρ.vars "raw.gate.i") ∧
  ρ.inp = initialIn ∧ ρ.out = initialOut

def resultTableBody : Com :=
  .seq producePreviousWireCell
    (.assign "raw.gate.i"
      (.add (.var "raw.gate.i") (.lit 1)))

def producePreviousWireTable : Com :=
  .seq (.assign "raw.gate.i" (.lit 0))
    (.while (.lt (.var "raw.gate.i")
      (.var "raw.gate.count"))
      resultTableBody)

theorem producePreviousWireTable_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (baseWires : ℕ)
    (hB : 9 < B)
    (hinputs : N * Nat.size M < B)
    (hgates : gates < B)
    (hwhole : baseWires + 9 * gates + 8 < B) :
    Spec B
      (fun σ =>
        RawSourceDescriptorArrays C σ ∧
        σ.vars "raw.gate.count" = gates ∧
        σ.vars "block.baseWires" = baseWires ∧
        (σ.arrs "block.previousWire").length = gates)
      producePreviousWireTable
      (fun σ τ =>
        RawSourceDescriptorArrays C τ ∧
        τ.arrs "block.previousWire" =
          previousWireWords C baseWires ∧
        τ.vars "raw.gate.i" = gates ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((9 + 6 +
          (4 * resultSlotDecision.height + 2) + 7 + 8)
        * gates + 6) := by
  intro σ ⟨hrawσ, hcountσ,
    hbaseσ, hlenσ⟩
  let I := ResultTableInvariant C baseWires
    σ.inp σ.out
  let P := 9 + 6 +
    (4 * resultSlotDecision.height + 2) + 7 + 4
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "raw.gate.i" < gates)
      resultTableBody
      (fun ρ θ => I θ ∧
        θ.vars "raw.gate.i" =
          ρ.vars "raw.gate.i" + 1) P := by
    intro ρ ⟨⟨hrawρ, hle, hcount,
      hbase, hprefix, hin, hout⟩, hlt⟩
    let k := ρ.vars "raw.gate.i"
    let i : Fin gates := ⟨k, hlt⟩
    have hlocal :
        baseWires + 9 * i.val + 8 < B := by
      dsimp [i]
      omega
    obtain ⟨υ, hrCell, hrawυ, hkυ,
      hprefixυ, hbaseυ, hinυ, houtυ⟩ :=
      (producePreviousWireCell_spec C
        baseWires i hB hinputs hgates hlocal)
        ρ ⟨hrawρ, rfl, hbase, hprefix⟩
    have hkB : k < B := hlt.trans hgates
    have hkNextB : k + 1 < B := by omega
    have eidx :
        (Expr.var "raw.gate.i").evalB B υ =
          some k := by
      simpa only [hkυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "raw.gate.i")
          (by simpa only [hkυ] using hkB))
    have eone : (Expr.lit 1).evalB B υ = some 1 :=
      evalB_lit (by omega)
    have enext :
        (Expr.add (.var "raw.gate.i") (.lit 1)).evalB B υ = some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eidx eone
          (by simpa only [hkυ, Bop.apply_add]
            using hkNextB))
    let θ := υ.setVar "raw.gate.i" (k + 1)
    have hrInc : Run B
        (.assign "raw.gate.i"
          (.add (.var "raw.gate.i") (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using Run.assign enext
    have hcountθ : θ.vars "raw.gate.count" =
        gates := by
      rw [show θ.vars "raw.gate.count" =
          υ.vars "raw.gate.count" by
            simp [θ, Env.setVar],
        hrCell.frame_var "raw.gate.count"
          (by decide)]
      exact hcount
    have hIθ : I θ := by
      refine ⟨?_, by simp [θ, Env.setVar]; omega,
        hcountθ, ?_, ?_, ?_, ?_⟩
      · simpa [θ, RawSourceDescriptorArrays]
          using hrawυ
      · simpa [θ] using hbaseυ
      · simpa [θ] using hprefixυ
      · simpa [θ, hinυ] using hin
      · simpa [θ, houtυ] using hout
    exact ⟨θ,
      by simpa [resultTableBody, P]
        using hrCell.seq hrInc,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "raw.gate.i" ≤ gates :=
    fun _ h => h.2.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "raw.gate.count" = gates :=
    fun _ h => h.2.2.1
  have hloop := Spec.forRangeZero
    "raw.gate.i" "raw.gate.count"
      I gates P hgates hle hcount hstep
  have hprefix0 : PrefixFilled
      (previousWireWords C baseWires)
      (σ.arrs "block.previousWire") 0 := by
    exact PrefixFilled.zero _ _
      (by rw [hlenσ, previousWireWords_length])
  have hpre : I (σ.setVar "raw.gate.i" 0) := by
    refine ⟨?_, by simp [Env.setVar],
      ?_, ?_, ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [RawSourceDescriptorArrays]
        using hrawσ
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using hbaseσ
    · simpa [Env.setVar] using hprefix0
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨hrawτ, _, _, _, hprefixτ, hinτ, houtτ⟩
  have harrayτ : τ.arrs "block.previousWire" =
      previousWireWords C baseWires := by
    exact PrefixFilled.finish _ _
      (by simpa [hcursorτ,
        previousWireWords_length] using hprefixτ)
  exact ⟨τ,
    by simpa [producePreviousWireTable, P]
      using hr,
    hrawτ, harrayτ, hcursorτ,
    hinτ, houtτ⟩

end StrongSpernerBoolBlockResultTableRAM
end FairDivision.FE.Hardness
