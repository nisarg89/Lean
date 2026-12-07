import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolBlockResultStepRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockResultTableRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Full previous-result wire table for a represented Boolean circuit

The exact same fixed counted loop fills the result-wire map for any
represented gate array, including the boundary-corrected parallel
circuit used in the paper.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGenericBoolBlockResultTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerGenericBoolGateMemory
open StrongSpernerGenericBoolBlockResultAddressRAM
open StrongSpernerGenericBoolBlockResultStepRAM
open StrongSpernerBoolBlockResultTableRAM
open StrongSpernerBoolResultSlotRAM
open MarketTagArrayPrefix

def GenericResultTableInvariant
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (baseWires : ℕ) (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  GenericBoolGateArrays Q ρ ∧
  ρ.vars "raw.gate.i" ≤ gates ∧
  ρ.vars "raw.gate.count" = gates ∧
  ρ.vars "block.baseWires" = baseWires ∧
  PrefixFilled (genericPreviousWireWords Q baseWires)
    (ρ.arrs "block.previousWire")
      (ρ.vars "raw.gate.i") ∧
  ρ.inp = initialIn ∧ ρ.out = initialOut

theorem produceGenericPreviousWireTable_spec
    {inputs outputs gates B : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (baseWires : ℕ)
    (hB : 9 < B)
    (hinputs : inputs < B)
    (hgates : gates < B)
    (hwhole : baseWires + 9 * gates + 8 < B) :
    Spec B
      (fun σ =>
        GenericBoolGateArrays Q σ ∧
        σ.vars "raw.gate.count" = gates ∧
        σ.vars "block.baseWires" = baseWires ∧
        (σ.arrs "block.previousWire").length = gates)
      producePreviousWireTable
      (fun σ τ =>
        GenericBoolGateArrays Q τ ∧
        τ.arrs "block.previousWire" =
          genericPreviousWireWords Q baseWires ∧
        τ.vars "raw.gate.i" = gates ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((9 + 6 +
          (4 * resultSlotDecision.height + 2) + 7 + 8)
        * gates + 6) := by
  intro σ ⟨hrawσ, hcountσ,
    hbaseσ, hlenσ⟩
  let I := GenericResultTableInvariant Q baseWires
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
      (produceGenericPreviousWireCell_spec Q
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
      · simpa [θ, GenericBoolGateArrays]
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
      (genericPreviousWireWords Q baseWires)
      (σ.arrs "block.previousWire") 0 := by
    exact PrefixFilled.zero _ _
      (by rw [hlenσ, genericPreviousWireWords_length])
  have hpre : I (σ.setVar "raw.gate.i" 0) := by
    refine ⟨?_, by simp [Env.setVar],
      ?_, ?_, ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [GenericBoolGateArrays]
        using hrawσ
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using hbaseσ
    · simpa [Env.setVar] using hprefix0
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨hrawτ, _, _, _, hprefixτ, hinτ, houtτ⟩
  have harrayτ : τ.arrs "block.previousWire" =
      genericPreviousWireWords Q baseWires := by
    exact PrefixFilled.finish _ _
      (by simpa [hcursorτ,
        genericPreviousWireWords_length] using hprefixτ)
  exact ⟨τ,
    by simpa [producePreviousWireTable, P]
      using hr,
    hrawτ, harrayτ, hcursorτ,
    hinτ, houtτ⟩

end StrongSpernerGenericBoolBlockResultTableRAM
end FairDivision.FE.Hardness
