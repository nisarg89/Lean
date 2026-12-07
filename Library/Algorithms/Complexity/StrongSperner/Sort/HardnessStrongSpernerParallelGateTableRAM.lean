import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelGateBlockRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Full fixed parallel Boolean gate-array copier

An outer copy cursor invokes the inner counted gate pass. The raw
numeric arrays are filled in exact copy-major order. This is the
physical expansion from a represented corrected unary circuit to the
parallel circuit consumed by the nine-gate Pure-Circuit producer.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerParallelGateTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerGenericBoolGateMemory
open StrongSpernerGenericBoolGateStoreRAM
open StrongSpernerParallelGateBlockRAM
open StrongSpernerRawGateArraysRAM
open MarketTagArrayPrefix

def copyParallelGateTableBody : Com :=
  .seq copyParallelGateBlock
    (.assign "parallel.copy"
      (.add (.var "parallel.copy") (.lit 1)))

def copyParallelGateTable : Com :=
  .seq (.assign "parallel.copy" (.lit 0))
    (.while (.lt (.var "parallel.copy")
      (.var "parallel.copy.count"))
      copyParallelGateTableBody)

def ParallelGateTableInvariant
    {K inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let P := parallelBoolCircuit K Q
  LabelBoolGateArrays Q ρ ∧
  ρ.vars "parallel.copy" ≤ K ∧
  ρ.vars "parallel.copy.count" = K ∧
  ρ.vars "label.input.count" = inputs ∧
  ρ.vars "label.gate.count" = gates ∧
  GenericBoolGatePrefixes P
    (gates * ρ.vars "parallel.copy") ρ ∧
  ρ.inp = initialIn ∧ ρ.out = initialOut

theorem copyParallelGateTable_spec
    {K inputs outputs gates B : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (hB : 9 < B)
    (hK : K < B)
    (hinputs : inputs < B)
    (hgates : gates < B)
    (hKinputs : K * inputs < B)
    (hKgates : K * gates < B)
    (hshift : ∀ copy : Fin K,
      ∀ i : Fin gates,
      inputs * copy.val < B ∧
      gates * copy.val < B ∧
      boolFirstOperand (Q.gate i) +
        inputs * copy.val < B ∧
      boolFirstOperand (Q.gate i) +
        gates * copy.val < B ∧
      boolSecondOperand (Q.gate i) +
        gates * copy.val < B) :
    let P := parallelBoolCircuit K Q
    Spec B
      (fun σ =>
        LabelBoolGateArrays Q σ ∧
        σ.vars "parallel.copy.count" = K ∧
        σ.vars "label.input.count" = inputs ∧
        σ.vars "label.gate.count" = gates ∧
        (σ.arrs "raw.kind").length = K * gates ∧
        (σ.arrs "raw.arg0").length = K * gates ∧
        (σ.arrs "raw.arg1").length = K * gates)
      copyParallelGateTable
      (fun σ τ =>
        GenericBoolGateArrays P τ ∧
        LabelBoolGateArrays Q τ ∧
        τ.vars "parallel.copy" = K ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (((58 * gates + 10) + 4) * K + 6) := by
  dsimp
  intro σ ⟨hlabelσ, hcountσ,
    hinputsσ, hgatesσ,
    hlenKindσ, hlenArg0σ,
    hlenArg1σ⟩
  let P := parallelBoolCircuit K Q
  let I := ParallelGateTableInvariant (K := K) Q
    σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "parallel.copy" < K)
      copyParallelGateTableBody
      (fun ρ θ => I θ ∧
        θ.vars "parallel.copy" =
          ρ.vars "parallel.copy" + 1)
      (58 * gates + 10) := by
    intro ρ ⟨⟨hlabelρ, hcursorLeρ,
      hcountρ, hinputsρ,
      hgatesρ, hprefixρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "parallel.copy"
    let copy : Fin K := ⟨k, hlt⟩
    obtain ⟨υ, hrBlock, hlabelυ,
      hprefixυ, hcopyυ, _,
      hinυ, houtυ⟩ :=
      (copyParallelGateBlock_spec Q copy
        hB hinputs hgates hKinputs hKgates
        (copy.isLt.trans hK)
        (hshift copy)) ρ
        ⟨hlabelρ, rfl,
          hinputsρ, hgatesρ, hprefixρ⟩
    have hkNextB : k + 1 < B := by omega
    have eidx :
        (Expr.var "parallel.copy").evalB B υ =
          some k := by
      simpa [hcopyυ, copy] using
        (evalB_var (B := B) (σ := υ)
          (x := "parallel.copy")
          (by simpa [hcopyυ, copy] using
            hlt.trans hK))
    have eone : (Expr.lit 1).evalB B υ =
        some 1 := evalB_lit (by omega)
    have enext :
        (Expr.add (.var "parallel.copy")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eidx eone
          (by simpa only [hcopyυ,
              Bop.apply_add] using hkNextB))
    let θ := υ.setVar "parallel.copy" (k + 1)
    have hrInc : Run B
        (.assign "parallel.copy"
          (.add (.var "parallel.copy")
            (.lit 1))) υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign enext
    have hIθ : I θ := by
      refine ⟨?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · simpa [θ, LabelBoolGateArrays]
          using hlabelυ
      · simp [θ]
        omega
      · rw [hrInc.frame_var "parallel.copy.count"
          (by decide),
          hrBlock.frame_var "parallel.copy.count"
            (by decide)]
        exact hcountρ
      · rw [hrInc.frame_var "label.input.count"
          (by decide),
          hrBlock.frame_var "label.input.count"
            (by decide)]
        exact hinputsρ
      · rw [hrInc.frame_var "label.gate.count"
          (by decide),
          hrBlock.frame_var "label.gate.count"
            (by decide)]
        exact hgatesρ
      · simpa [θ, k, copy, GenericBoolGatePrefixes] using hprefixυ
      · simpa [θ, hinυ] using hinρ
      · simpa [θ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [copyParallelGateTableBody,
        Nat.mul_add, Nat.add_assoc]
        using hrBlock.seq hrInc,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "parallel.copy" ≤ K :=
    fun _ h => h.2.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "parallel.copy.count" = K :=
    fun _ h => h.2.2.1
  have hloop := Spec.forRangeZero
    "parallel.copy" "parallel.copy.count"
      I K (58 * gates + 10) hK
      hle hcount hstep
  have hprefix0 : GenericBoolGatePrefixes P
      0 σ := by
    exact genericBoolGatePrefixes_zero P σ
      hlenKindσ hlenArg0σ hlenArg1σ
  have hpre : I
      (σ.setVar "parallel.copy" 0) := by
    refine ⟨?_, by simp [Env.setVar],
      ?_, ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [LabelBoolGateArrays] using hlabelσ
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using hinputsσ
    · simpa [Env.setVar] using hgatesσ
    · simpa [Env.setVar,
        GenericBoolGatePrefixes] using hprefix0
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨hlabelτ, _, _, _, _,
      hprefixτ, hinτ, houtτ⟩
  have hfull : GenericBoolGatePrefixes P
      (K * gates) τ := by
    simpa [hcursorτ, Nat.mul_comm]
      using hprefixτ
  have harrays : GenericBoolGateArrays P τ :=
    genericBoolGatePrefixes_finish P τ hfull
  exact ⟨τ,
    by simpa [copyParallelGateTable]
      using hr,
    harrays, hlabelτ, hcursorτ,
    hinτ, houtτ⟩

end StrongSpernerParallelGateTableRAM
end FairDivision.FE.Hardness
