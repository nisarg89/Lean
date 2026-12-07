import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedPriceEntryRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZMalformedEntryRAM

/-!
# The existing uniform rational-price parser's single step

These exact native definitions and accepted/rejected step proofs were moved
unchanged from HardnessHZUniformPriceRAM. Its facade reexports this owner.
The count-one canonical-entry parser needs these facts, not allocation
traversal, general price-list traces or the outer count-loop induction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZUniformPriceRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM HZTaggedSymbolInputRAM
open HZTaggedEntryLoopRAM HZPriceEntryRAM
open HZGuardedPriceEntryRAM

/-- One fixed entry step. The valid branch commits a rational coordinate
at the current index, then advances; the invalid branch terminates the
outer traversal without calling the rational finalizer. -/
def uniformHZPriceEntryStep : Com :=
  .seq readRationalEntrySymbols
    (.ite (.eq (.var "input.valid") (.lit 1))
      (.seq (finishAndStorePrice "hz.price")
        (.assign "vec.i"
          (.add (.var "vec.i") (.lit 1))))
      (.assign "vec.i"
        (.var "hz.price.count")))

/-- One fixed finite program for every threshold-price count. The
count is a register set by the source-word header, not a Lean parameter
in the command syntax. -/
def uniformGuardedHZPrices : Com :=
  .seq (.assign "vec.i" (.lit 0))
    (.while
      (.lt (.var "vec.i")
        (.var "hz.price.count"))
      uniformHZPriceEntryStep)

/-- One accepted entry of the fixed program stores exactly the
public rational decoder's value and advances the mutable coordinate
index. This is the nontrivial positive branch used by the forthcoming
uniform outer-loop invariant. -/
theorem uniformHZPriceEntryStep_accepted
    (B i : ℕ) (prices : List ℚ)
    (symbols : List (Bool ⊕ Bool))
    (tail : List Bool)
    (hi : i < prices.length)
    (hiB : i + 1 < B)
    (hB : 2 < B)
    (hentryB :
      (bitWords (framedEntryBits symbols tail)).length < B)
    (htracksB : 2 ^ (symbols.length + 1) < B) :
    Spec B
      (fun σ =>
        Represents "hz.price" prices σ ∧
        σ.vars "vec.i" = i ∧
        σ.inp = bitWords (framedEntryBits symbols tail) ∧
        σ.vars "input.remaining" =
          (bitWords (framedEntryBits symbols tail)).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      uniformHZPriceEntryStep
      (fun σ τ =>
        Represents "hz.price"
          (prices.set i
            (decodeRationalSymbolsDirect symbols)) τ ∧
        τ.vars "vec.i" = i + 1 ∧
        τ.inp = bitWords tail ∧
        τ.vars "input.remaining" =
          (bitWords tail).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.out = σ.out)
      (200 * symbols.length + 200) := by
  intro σ ⟨hrep, hindex, hinp,
    hremaining, hvalid, hbounded⟩
  obtain ⟨υ, hread, hinpυ, hremainingυ,
    hvalidυ, hnumυ, hdenυ, houtυ⟩ :=
    readRationalEntrySymbols_spec B symbols tail
      hB hentryB htracksB σ
      ⟨hinp, hremaining, hvalid, hbounded⟩
  have hrepυ : Represents "hz.price" prices υ := by
    have harr : υ.arrs = σ.arrs :=
      hread.frame_arrs_eqOn (by decide)
    simpa [Represents, harr] using hrep
  have hindexυ : υ.vars "vec.i" = i := by
    rw [hread.frame_var "vec.i" (by decide)]
    exact hindex
  obtain ⟨θ, hfinish, hstored, hinpθ,
    hremainingθ, hvalidθ, houtθ⟩ :=
    finishAndStorePrice_spec B i "hz.price"
      prices symbols hi (by omega) hB htracksB
      υ ⟨hrepυ, hindexυ, hnumυ, hdenυ⟩
  have hindexθ : θ.vars "vec.i" = i := by
    rw [hfinish.frame_var "vec.i" (by decide)]
    exact hindexυ
  have hindexEvalθ : (Expr.var "vec.i").evalB B θ = some i := by
    simpa only [hindexθ] using
      (evalB_var (B := B) (σ := θ) (x := "vec.i")
        (by simpa only [hindexθ] using (show i < B by omega)))
  have hvalue :
      (Expr.add (.var "vec.i") (.lit 1)).evalB B θ =
        some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hindexEvalθ
        (evalB_lit (by omega : 1 < B))
        (by simpa only [Bop.apply_add] using hiB))
  let τ := θ.setVar "vec.i" (i + 1)
  have hincrement : Run B
      (.assign "vec.i"
        (.add (.var "vec.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hvalue
  have hvalidEvalυ : (Expr.var "input.valid").evalB B υ = some 1 := by
    simpa only [hvalidυ] using
      (evalB_var (B := B) (σ := υ) (x := "input.valid")
        (by simpa only [hvalidυ] using (show 1 < B by omega)))
  have hcond :
      (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
        some true := by
    simpa using
      (evalB_condEq hvalidEvalυ (evalB_lit (by omega : 1 < B)))
  have hbranch : Run B
      (.ite (.eq (.var "input.valid") (.lit 1))
        (.seq (finishAndStorePrice "hz.price")
          (.assign "vec.i"
            (.add (.var "vec.i") (.lit 1))))
        (.assign "vec.i"
          (.var "hz.price.count")))
      υ τ
      ((36 * (entryDenominatorCode symbols).size + 69) +
        4 + 4) := by
    exact (Run.ite_true
      (d := .assign "vec.i" (.var "hz.price.count"))
      hcond (hfinish.seq hincrement)).mono
        (K' := (36 * (entryDenominatorCode symbols).size + 69) + 4 + 4)
        (by simp only [Cond.size, Expr.size]; omega)
  have hdenSize :
      (entryDenominatorCode symbols).size ≤
        symbols.length + 1 := by
    have hcode := decodeNaturalBits_lt_pow
      (symbols.filterMap Sum.getRight?)
    have hsize := Nat.size_le.2 hcode
    exact hsize.trans (by
      have hfilter :=
        HZTaggedEntryLoopRAM.filterRight_length_le symbols
      omega)
  have hrun : Run B uniformHZPriceEntryStep
      σ τ (200 * symbols.length + 200) := by
    simpa [uniformHZPriceEntryStep] using
      (hread.seq hbranch).mono
        (K' := 200 * symbols.length + 200) (by omega)
  refine ⟨τ, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have harr : τ.arrs = θ.arrs :=
      hincrement.frame_arrs_eqOn (by decide)
    simpa [Represents, harr] using hstored
  · simp [τ, Env.setVar]
  · rw [hincrement.frame_inp (by decide), hinpθ]
    exact hinpυ
  · rw [hincrement.frame_var "input.remaining"
      (by decide), hremainingθ]
    exact hremainingυ
  · rw [hincrement.frame_var "input.valid"
      (by decide), hvalidθ]
    exact hvalidυ
  · rw [hincrement.out_eq (by decide), houtθ, houtυ]

/-- A malformed rational entry sets the loop index to the
public price count and preserves the price array. The
rational finalizer is never called on this branch. -/
theorem uniformHZPriceEntryStep_rejected
    (B i count : ℕ) (prices : List ℚ)
    (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hcountB : count < B)
    (hreject :
      FairDivision.FE.parseRationalEntryPrefix bits = none) :
    Spec B
      (fun σ =>
        Represents "hz.price" prices σ ∧
        σ.vars "vec.i" = i ∧
        σ.vars "hz.price.count" = count ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      uniformHZPriceEntryStep
      (fun σ τ =>
        Represents "hz.price" prices τ ∧
        τ.vars "vec.i" = count ∧
        τ.vars "hz.price.count" = count ∧
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 0 ∧
        τ.out = σ.out)
      (100 * bits.length + 140) := by
  intro σ ⟨hrep, _, hcount, hinp,
    hremaining, hvalid, hbounded⟩
  obtain ⟨υ, hread, hinpυ,
    hremainingυ, hvalidυ, houtυ⟩ :=
    HZMalformedEntryRAM.rejectedEntryRAM_spec
      B bits hB hreject σ
      ⟨hinp, hremaining, hvalid, hbounded⟩
  have hcountυ : υ.vars "hz.price.count" =
      count := by
    rw [hread.frame_var "hz.price.count"
      (by decide)]
    exact hcount
  have hTwo : 2 ≤ 2 ^ (bits.length + 1) := by
    have hPositive : 0 < 2 ^ bits.length := by positivity
    rw [pow_succ]
    omega
  have hOne : 1 < B := by omega
  have hvalidEvalυ : (Expr.var "input.valid").evalB B υ = some 0 := by
    simpa only [hvalidυ] using
      (evalB_var (B := B) (σ := υ) (x := "input.valid")
        (by simpa only [hvalidυ] using (show 0 < B by omega)))
  have hcond :
      (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
        some false := by
    simpa using (evalB_condEq hvalidEvalυ (evalB_lit hOne))
  have hcountEvalυ : (Expr.var "hz.price.count").evalB B υ = some count := by
    simpa only [hcountυ] using
      (evalB_var (B := B) (σ := υ) (x := "hz.price.count")
        (by simpa only [hcountυ] using hcountB))
  let τ := υ.setVar "vec.i" count
  have hassign : Run B
      (.assign "vec.i"
        (.var "hz.price.count"))
      υ τ 2 := by
    simpa [τ, Expr.size] using Run.assign hcountEvalυ
  have hbranch : Run B
      (.ite (.eq (.var "input.valid") (.lit 1))
        (.seq (finishAndStorePrice "hz.price")
          (.assign "vec.i"
            (.add (.var "vec.i") (.lit 1))))
        (.assign "vec.i"
          (.var "hz.price.count")))
      υ τ 6 := by
    simpa [Cond.size, Expr.size] using
      (Run.ite_false
        (c := .seq (finishAndStorePrice
          "hz.price")
          (.assign "vec.i"
            (.add (.var "vec.i") (.lit 1))))
        hcond hassign)
  have hrun : Run B uniformHZPriceEntryStep
      σ τ (100 * bits.length + 140) := by
    simpa [uniformHZPriceEntryStep] using
      (hread.seq hbranch).mono
        (K' := 100 * bits.length + 140) (by omega)
  refine ⟨τ, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have harrRead : υ.arrs = σ.arrs :=
      hread.frame_arrs_eqOn (by decide)
    have harrAssign : τ.arrs = υ.arrs :=
      hassign.frame_arrs_eqOn (by decide)
    simpa [Represents, harrAssign, harrRead] using hrep
  · simp [τ, Env.setVar]
  · rw [hassign.frame_var "hz.price.count"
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

end HZUniformPriceRAM
end FairDivision.FE.Hardness
