import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterInputCellRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterStepLoadRAM
import Mathlib.Tactic

/-!
# Full physical input-wire map for one sorter coordinate

The fixed copy loop computes all `q+1` corrected label output-wire
addresses and fills the live wire-map array. Its exact final value is
the symbolic initial map of the paper's comparator network. Source
only; uncompiled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterInputTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterInputWireNumeric
open StrongSpernerSorterInputCellRAM
open StrongSpernerSorterStepLoadRAM
open MarketTagArrayPrefix

/-- One arithmetic cell and one copy-counter increment. -/
def sorterInputTableBody : Com :=
  .seq emitSorterInputCell
    (.assign "sorter.copy"
      (.add (.var "sorter.copy")
        (.lit 1)))

def emitSorterInputTable : Com :=
  .seq (.assign "sorter.copy" (.lit 0))
    (.while (.lt (.var "sorter.copy") (.var "sorter.copy.limit")) sorterInputTableBody)

private def Invariant
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (coordinate : Fin N)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let target := sorterInputWireWords
    C q coordinate
  ρ.vars "sorter.copy" ≤ q + 1 ∧
    ρ.vars "sorter.copy.limit" = q + 1 ∧
    ρ.vars "sorter.correctedGates" =
      N * unaryDecoderGates M + gates + N * 4 ∧
    ρ.vars "sorter.correctedOutputGate" =
      correctedOutputAddress N M gates
        coordinate.val ∧
    ρ.vars "sorter.labelBase" =
      labelBoolWireBase N M q ∧
    PrefixFilled target
      (ρ.arrs "sorter.wireMap")
      (ρ.vars "sorter.copy") ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

/-- The initialized numeric array equals the actual paper sorter
input map, with a linear number of bounded RAM steps. -/
theorem emitSorterInputTable_spec
    {N M gates q B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N)
    (hB : 9 < B)
    (hK : q + 1 < B)
    (hWires : C.labelStageWires q < B) :
    Spec B
      (fun σ =>
        σ.vars "sorter.copy.limit" = q + 1 ∧
        σ.vars "sorter.correctedGates" =
          N * unaryDecoderGates M + gates + N * 4 ∧
        σ.vars "sorter.correctedOutputGate" =
          correctedOutputAddress N M gates
            coordinate.val ∧
        σ.vars "sorter.labelBase" =
          labelBoolWireBase N M q ∧
        (σ.arrs "sorter.wireMap").length =
          q + 1)
      emitSorterInputTable
      (fun σ τ =>
        WireMapArray
          (parallelSorterBefore
            (C.labelStageOutputWireAt (q := q) hM)
            coordinate) τ ∧
        τ.vars "sorter.copy" = q + 1 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((21 + 4 + 4) * (q + 1) + 6) := by
  intro σ ⟨hlimitσ, hGatesσ,
    hOutputσ, hBaseσ, hLengthσ⟩
  let target := sorterInputWireWords
    C q coordinate
  let I := Invariant C q coordinate
    σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "sorter.copy" < q + 1)
      sorterInputTableBody
      (fun ρ θ => I θ ∧
        θ.vars "sorter.copy" =
          ρ.vars "sorter.copy" + 1)
      (21 + 4) := by
    intro ρ ⟨⟨hle, hlimitρ,
      hGatesρ, hOutputρ,
      hBaseρ, hPrefixρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "sorter.copy"
    let copy : Fin (q + 1) :=
      ⟨k, hlt⟩
    have hValueB :
        sorterInputWireAddress N M gates q
          coordinate.val k < B := by
      rw [← labelStageOutputWireAt_numeric
        C hM coordinate copy]
      exact (C.labelStageOutputWireAt
        hM coordinate copy).isLt.trans
          hWires
    obtain ⟨υ, rCell, hPrefixυ,
      hCopyυ, hinυ, houtυ⟩ :=
      (emitSorterInputCell_spec
        C coordinate copy hB hK
        hValueB)
        ρ ⟨rfl, hGatesρ,
          hOutputρ, hBaseρ,
          hPrefixρ⟩
    have eNext :
        (Expr.add (.var "sorter.copy")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      have hCopy : υ.vars "sorter.copy" = k := hCopyυ
      simpa only [Bop.apply_add, hCopy] using
        (evalB_bin (op := .add)
          (evalB_var (B := B) (σ := υ)
            (x := "sorter.copy")
            (by simpa only [hCopy] using
              (copy.isLt.trans hK)))
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hCopy,
            Bop.apply_add] using
            (by omega : k + 1 < B)))
    let θ := υ.setVar "sorter.copy"
      (k + 1)
    have rIncrement : Run B
        (.assign "sorter.copy"
          (.add (.var "sorter.copy")
            (.lit 1))) υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBody : Run B sorterInputTableBody
        ρ θ (21 + 4) := by
      simpa [sorterInputTableBody] using
        rCell.seq rIncrement
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · rw [rBody.frame_var
          "sorter.copy.limit" (by decide)]
        exact hlimitρ
      · rw [rBody.frame_var
          "sorter.correctedGates"
            (by decide)]
        exact hGatesρ
      · rw [rBody.frame_var
          "sorter.correctedOutputGate"
            (by decide)]
        exact hOutputρ
      · rw [rBody.frame_var
          "sorter.labelBase" (by decide)]
        exact hBaseρ
      · simpa [θ, target] using hPrefixυ
      · exact rBody.frame_inp
          (by decide) |>.trans hinρ
      · exact rBody.out_eq
          (by decide) |>.trans houtρ
    exact ⟨θ, rBody, hIθ,
      by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "sorter.copy" ≤ q + 1 :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "sorter.copy.limit" = q + 1 :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "sorter.copy" "sorter.copy.limit"
    I (q + 1) (21 + 4) hK
    hle hcount hstep
  have hpre : I
      (σ.setVar "sorter.copy" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hlimitσ
    · simpa [Env.setVar] using hGatesσ
    · simpa [Env.setVar] using hOutputσ
    · simpa [Env.setVar] using hBaseσ
    · exact PrefixFilled.zero target
        _ (by simpa [target,
          sorterInputWireWords_length,
          Env.setVar] using hLengthσ)
  obtain ⟨τ, hr, hIτ, hcopyτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, _, _, _, hPrefixτ,
      hinτ, houtτ⟩
  have hExact : τ.arrs "sorter.wireMap" =
      sorterInputWireWords C q coordinate := by
    exact PrefixFilled.finish
      target _
      (by simpa [target, hcopyτ,
        sorterInputWireWords_length]
        using hPrefixτ)
  have hMap : WireMapArray
      (parallelSorterBefore
        (C.labelStageOutputWireAt (q := q) hM)
        coordinate) τ := by
    change τ.arrs "sorter.wireMap" =
      StrongSpernerSorterScheduleWords.wireWords
        (parallelSorterBefore
          (C.labelStageOutputWireAt (q := q) hM)
          coordinate)
    rw [hExact]
    exact sorterInputWireWords_eq_wireWords
      C hM q coordinate
  exact ⟨τ,
    by simpa [emitSorterInputTable]
      using hr,
    hMap, hcopyτ, hinτ, houtτ⟩

end StrongSpernerSorterInputTableRAM
end FairDivision.FE.Hardness
