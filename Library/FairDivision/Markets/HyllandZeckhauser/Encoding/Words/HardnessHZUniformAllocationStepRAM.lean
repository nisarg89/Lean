import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceTableRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZMalformedEntryRAM
import Lax109476Proofs.RamAutomaticLayout

/-!
# One fixed HZ allocation-entry validation step

The allocation field is not used numerically by the threshold decoder.
One fixed step scans an entry, advances the runtime counter on success,
and jumps to the count on truncation. No market dimension is embedded
in the command syntax.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZUniformAllocationStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM HZTaggedSymbolInputRAM
open HZTaggedEntryLoopRAM HZEntryTrace
open HZPriceTableRAM HZMalformedEntryRAM

/-- The complete fixed allocation-entry command. -/
def uniformAllocationEntryStep : Com :=
  .seq readRationalEntrySymbols
    (.ite (.eq (.var "input.valid") (.lit 1))
      (.assign "hz.alloc.i"
        (.add (.var "hz.alloc.i") (.lit 1)))
      (.assign "hz.alloc.i"
        (.var "hz.alloc.count")))

/-- A complete entry consumes its exact public frame and advances the
allocation cursor. The rational tracks are intentionally discarded. -/
theorem uniformAllocationEntryStep_accepted
    (B i : ℕ) (symbols : List (Bool ⊕ Bool))
    (tail : List Bool)
    (hiB : i + 1 < B)
    (hB : 2 < B)
    (hentryB :
      (bitWords (framedEntryBits symbols tail)).length < B)
    (htracksB : 2 ^ (symbols.length + 1) < B) :
    Spec B
      (fun σ =>
        σ.vars "hz.alloc.i" = i ∧
        σ.inp = bitWords (framedEntryBits symbols tail) ∧
        σ.vars "input.remaining" =
          (bitWords (framedEntryBits symbols tail)).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      uniformAllocationEntryStep
      (fun σ τ =>
        τ.vars "hz.alloc.i" = i + 1 ∧
        τ.inp = bitWords tail ∧
        τ.vars "input.remaining" =
          (bitWords tail).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.out = σ.out)
      (100 * symbols.length + 50) := by
  intro σ ⟨hi, hinp, hremaining,
    hvalid, hbounded⟩
  obtain ⟨υ, hread, hinpυ, hremainingυ,
    hvalidυ, _, _, houtυ⟩ :=
    readRationalEntrySymbols_spec B symbols tail
      hB hentryB htracksB σ
      ⟨hinp, hremaining, hvalid, hbounded⟩
  have hiυ : υ.vars "hz.alloc.i" = i := by
    rw [hread.frame_var "hz.alloc.i" (by decide)]
    exact hi
  have hvalidEval : (Expr.var "input.valid").evalB B υ = some 1 := by
    simpa only [hvalidυ] using
      (evalB_var (B := B) (σ := υ) (x := "input.valid")
        (by simpa only [hvalidυ] using (show 1 < B by omega)))
  have hcond :
      (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
        some true := by
    simpa using (evalB_condEq hvalidEval (evalB_lit (by omega : 1 < B)))
  have hvalue :
      (Expr.add (.var "hz.alloc.i") (.lit 1)).evalB B υ =
        some (i + 1) := by
    have hindexEval : (Expr.var "hz.alloc.i").evalB B υ = some i := by
      simpa only [hiυ] using
        (evalB_var (B := B) (σ := υ) (x := "hz.alloc.i")
          (by simpa only [hiυ] using (show i < B by omega)))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hindexEval
        (evalB_lit (by omega : 1 < B))
        (by simpa only [Bop.apply_add] using hiB))
  let τ := υ.setVar "hz.alloc.i" (i + 1)
  have hincrement : Run B
      (.assign "hz.alloc.i"
        (.add (.var "hz.alloc.i") (.lit 1)))
      υ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hvalue
  have hbranch : Run B
      (.ite (.eq (.var "input.valid") (.lit 1))
        (.assign "hz.alloc.i"
          (.add (.var "hz.alloc.i") (.lit 1)))
        (.assign "hz.alloc.i"
          (.var "hz.alloc.count")))
      υ τ 8 := by
    simpa [Cond.size, Expr.size] using
      (Run.ite_true
        (d := .assign "hz.alloc.i"
          (.var "hz.alloc.count"))
        hcond hincrement)
  have hrun : Run B uniformAllocationEntryStep
      σ τ (100 * symbols.length + 50) := by
    simpa [uniformAllocationEntryStep] using
      (hread.seq hbranch).mono (by omega)
  refine ⟨τ, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · simp [τ, Env.setVar]
  · rw [hincrement.frame_inp (by decide)]
    exact hinpυ
  · rw [hincrement.frame_var "input.remaining"
      (by decide)]
    exact hremainingυ
  · rw [hincrement.frame_var "input.valid"
      (by decide)]
    exact hvalidυ
  · rw [hincrement.out_eq (by decide), houtυ]

/-- On an incomplete entry the same fixed command jumps to the count
and preserves the empty/default output. -/
theorem uniformAllocationEntryStep_rejected
    (B i count : ℕ) (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hcountB : count < B)
    (hreject :
      FairDivision.FE.parseRationalEntryPrefix bits = none) :
    Spec B
      (fun σ =>
        σ.vars "hz.alloc.i" = i ∧
        σ.vars "hz.alloc.count" = count ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      uniformAllocationEntryStep
      (fun σ τ =>
        τ.vars "hz.alloc.i" = count ∧
        τ.vars "hz.alloc.count" = count ∧
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 0 ∧
        τ.out = σ.out)
      (100 * bits.length + 140) := by
  intro σ ⟨_, hcount, hinp,
    hremaining, hvalid, hbounded⟩
  obtain ⟨υ, hread, hinpυ,
    hremainingυ, hvalidυ, houtυ⟩ :=
    rejectedEntryRAM_spec B bits hB hreject σ
      ⟨hinp, hremaining, hvalid, hbounded⟩
  have hcountυ : υ.vars "hz.alloc.count" = count := by
    rw [hread.frame_var "hz.alloc.count" (by decide)]
    exact hcount
  have hTwo : 2 ≤ 2 ^ (bits.length + 1) := by
    have hPositive : 0 < 2 ^ bits.length := by positivity
    rw [pow_succ]
    omega
  have hOne : 1 < B := by omega
  have hvalidEval : (Expr.var "input.valid").evalB B υ = some 0 := by
    simpa only [hvalidυ] using
      (evalB_var (B := B) (σ := υ) (x := "input.valid")
        (by simpa only [hvalidυ] using (show 0 < B by omega)))
  have hcond :
      (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
        some false := by
    simpa using (evalB_condEq hvalidEval (evalB_lit hOne))
  let τ := υ.setVar "hz.alloc.i" count
  have hassign : Run B
      (.assign "hz.alloc.i" (.var "hz.alloc.count"))
      υ τ 2 := by
    have hcountEval : (Expr.var "hz.alloc.count").evalB B υ = some count := by
      simpa only [hcountυ] using
        (evalB_var (B := B) (σ := υ) (x := "hz.alloc.count")
          (by simpa only [hcountυ] using hcountB))
    simpa [τ, Expr.size] using (Run.assign hcountEval)
  have hbranch : Run B
      (.ite (.eq (.var "input.valid") (.lit 1))
        (.assign "hz.alloc.i"
          (.add (.var "hz.alloc.i") (.lit 1)))
        (.assign "hz.alloc.i"
          (.var "hz.alloc.count")))
      υ τ 6 := by
    simpa [Cond.size, Expr.size] using
      (Run.ite_false
        (c := .assign "hz.alloc.i"
          (.add (.var "hz.alloc.i") (.lit 1)))
        hcond hassign)
  have hrun : Run B uniformAllocationEntryStep
      σ τ (100 * bits.length + 140) := by
    simpa [uniformAllocationEntryStep] using
      (hread.seq hbranch).mono (by omega)
  refine ⟨τ, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [τ, Env.setVar]
  · rw [hassign.frame_var "hz.alloc.count"
      (by decide)]
    exact hcountυ
  · rw [hassign.frame_inp (by decide)]
    exact hinpυ
  · rw [hassign.frame_var "input.remaining"
      (by decide)]
    exact hremainingυ
  · rw [hassign.frame_var "input.valid"
      (by decide)]
    exact hvalidυ
  · rw [hassign.out_eq (by decide), houtυ]

end HZUniformAllocationStepRAM
end FairDivision.FE.Hardness
