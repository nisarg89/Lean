import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelGateCopyRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# One full copy of the corrected Boolean gate table

This fixed counted loop traverses one source gate bank, emitting the
copy's records in exact copy-major address order.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerParallelGateBlockRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerParallelGateCopyRAM
open StrongSpernerGenericBoolGateStoreRAM
open StrongSpernerParallelNumericGateArrays
open MarketTagArrayPrefix

def copyParallelGateBlockBody : Com :=
  .seq copyOneParallelBoolGate
    (.assign "parallel.gate.i"
      (.add (.var "parallel.gate.i") (.lit 1)))

def copyParallelGateBlock : Com :=
  .seq (.assign "parallel.gate.i" (.lit 0))
    (.while (.lt (.var "parallel.gate.i")
      (.var "label.gate.count"))
      copyParallelGateBlockBody)

def ParallelGateBlockInvariant
    {K inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (copy : Fin K)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let P := parallelBoolCircuit K Q
  LabelBoolGateArrays Q ρ ∧
  ρ.vars "parallel.copy" = copy.val ∧
  ρ.vars "parallel.gate.i" ≤ gates ∧
  ρ.vars "label.input.count" = inputs ∧
  ρ.vars "label.gate.count" = gates ∧
  GenericBoolGatePrefixes P
    (gates * copy.val +
      ρ.vars "parallel.gate.i") ρ ∧
  ρ.inp = initialIn ∧ ρ.out = initialOut

theorem copyParallelGateBlock_spec
    {K inputs outputs gates B : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (copy : Fin K)
    (hB : 9 < B)
    (hinputs : inputs < B)
    (hgates : gates < B)
    (hKinputs : K * inputs < B)
    (hKgates : K * gates < B)
    (hcopyB : copy.val < B)
    (hshift : ∀ i : Fin gates,
      inputs * copy.val < B ∧
      gates * copy.val < B ∧
      StrongSpernerRawGateArraysRAM.boolFirstOperand (Q.gate i) +
        inputs * copy.val < B ∧
      StrongSpernerRawGateArraysRAM.boolFirstOperand (Q.gate i) +
        gates * copy.val < B ∧
      StrongSpernerRawGateArraysRAM.boolSecondOperand (Q.gate i) +
        gates * copy.val < B) :
    let P := parallelBoolCircuit K Q
    Spec B
      (fun σ =>
        LabelBoolGateArrays Q σ ∧
        σ.vars "parallel.copy" = copy.val ∧
        σ.vars "label.input.count" = inputs ∧
        σ.vars "label.gate.count" = gates ∧
        GenericBoolGatePrefixes P
          (gates * copy.val) σ)
      copyParallelGateBlock
      (fun σ τ =>
        LabelBoolGateArrays Q τ ∧
        GenericBoolGatePrefixes P
          (gates * (copy.val + 1)) τ ∧
        τ.vars "parallel.copy" = copy.val ∧
        τ.vars "parallel.gate.i" = gates ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((50 + 4 + 4) * gates + 6) := by
  dsimp
  intro σ ⟨hlabelσ, hcopyσ,
    hinputsσ, hgatesσ, hprefixσ⟩
  let P := parallelBoolCircuit K Q
  let I := ParallelGateBlockInvariant Q copy
    σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "parallel.gate.i" < gates)
      copyParallelGateBlockBody
      (fun ρ θ => I θ ∧
        θ.vars "parallel.gate.i" =
          ρ.vars "parallel.gate.i" + 1)
      (50 + 4) := by
    intro ρ ⟨⟨hlabelρ, hcopyρ,
      hcursorLeρ, hinputsρ,
      hgatesρ, hprefixρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "parallel.gate.i"
    let i : Fin gates := ⟨k, hlt⟩
    let address : Fin (K * gates) :=
      finProdFinEquiv (copy, i)
    have hprefixAddress :
        GenericBoolGatePrefixes P
          address.val ρ := by
      simpa [address,
        finProdFinEquiv_numeric,
        Nat.add_comm] using hprefixρ
    obtain ⟨υ, hrCell, hlabelυ,
      hprefixυ, hcopyυ, hiυ,
      hinυ, houtυ⟩ :=
      (copyOneParallelBoolGate_spec Q copy i
        hB hinputs hgates hKinputs hKgates
        (hshift i).1 (hshift i).2.1
        (hshift i).2.2.1
        (hshift i).2.2.2.1
        (hshift i).2.2.2.2)
        ρ ⟨hlabelρ, hcopyρ, rfl,
          hinputsρ, hgatesρ,
          hprefixAddress⟩
    have hkNextB : k + 1 < B := by omega
    have eidx :
        (Expr.var "parallel.gate.i").evalB B υ =
          some k := by
      simpa [hiυ, i] using
        (evalB_var (B := B) (σ := υ)
          (x := "parallel.gate.i")
          (by simpa [hiυ, i] using
            hlt.trans hgates))
    have eone : (Expr.lit 1).evalB B υ =
        some 1 := evalB_lit (by omega)
    have enext :
        (Expr.add (.var "parallel.gate.i")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eidx eone
          (by simpa only [hiυ,
              Bop.apply_add] using hkNextB))
    let θ := υ.setVar "parallel.gate.i"
      (k + 1)
    have hrInc : Run B
        (.assign "parallel.gate.i"
          (.add (.var "parallel.gate.i")
            (.lit 1))) υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign enext
    have hlabelθ : LabelBoolGateArrays Q θ := by
      simpa [θ, LabelBoolGateArrays]
        using hlabelυ
    have hIθ : I θ := by
      refine ⟨hlabelθ, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · simpa [θ] using hcopyυ
      · simp [θ]
        omega
      · rw [hrInc.frame_var "label.input.count"
          (by decide),
          hrCell.frame_var "label.input.count"
            (by decide)]
        exact hinputsρ
      · rw [hrInc.frame_var "label.gate.count"
          (by decide),
          hrCell.frame_var "label.gate.count"
            (by decide)]
        exact hgatesρ
      · simpa [θ, address, i, GenericBoolGatePrefixes,
          finProdFinEquiv_numeric,
          Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hprefixυ
      · simpa [θ, hinυ] using hinρ
      · simpa [θ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [copyParallelGateBlockBody]
        using hrCell.seq hrInc,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "parallel.gate.i" ≤ gates :=
    fun _ h => h.2.2.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "label.gate.count" = gates :=
    fun _ h => h.2.2.2.2.1
  have hloop := Spec.forRangeZero
    "parallel.gate.i" "label.gate.count"
      I gates (50 + 4) hgates hle hcount hstep
  have hpre : I
      (σ.setVar "parallel.gate.i" 0) := by
    refine ⟨?_, ?_, by simp [Env.setVar],
      ?_, ?_, ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [LabelBoolGateArrays] using hlabelσ
    · simpa [Env.setVar] using hcopyσ
    · simpa [Env.setVar] using hinputsσ
    · simpa [Env.setVar] using hgatesσ
    · simpa [Env.setVar,
        GenericBoolGatePrefixes] using hprefixσ
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨hlabelτ, hcopyτ, _, _, _,
      hprefixτ, hinτ, houtτ⟩
  refine ⟨τ, ?_, hlabelτ,
    ?_, hcopyτ, hcursorτ, hinτ, houtτ⟩
  · simpa [copyParallelGateBlock]
      using hr
  · simpa [hcursorτ, Nat.mul_succ,
      Nat.add_comm] using hprefixτ

end StrongSpernerParallelGateBlockRAM
end FairDivision.FE.Hardness
