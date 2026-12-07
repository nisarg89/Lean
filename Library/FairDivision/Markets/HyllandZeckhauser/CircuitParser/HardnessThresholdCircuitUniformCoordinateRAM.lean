import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerSetupRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerWordBound
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerInitRAM
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedPriceEntryRAM
import Lax109476Proofs.RamAutomaticLayout

/-!
# Fixed-program threshold-coordinate scan

The earlier guarded rational-coordinate parser recursively unrolls once
per coordinate, making its program size depend on the source circuit.
This replacement is one closed IMP+ command. Its mutable `vec.i` index
and `circuit.coord.count` bound are numeric registers, so the same
program text scans every answer dimension. At a malformed entry it
sets the index to the count and leaves `input.valid = 0`; the caller's
output guard then emits the empty default.

The program and its automatic compiler layout are concrete. Its
all-word trace equivalence and polynomial physical-time theorem are
still to be proved before it can replace the unrolled parser in the
TM2 witness. No such theorem is assumed or asserted here.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitUniformCoordinateRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM HZTaggedSymbolInputRAM
open HZTaggedEntryLoopRAM HZPriceEntryRAM
open HZEntryTrace HZPriceTableRAM
open HZGuardedPriceEntryRAM

/-- One fixed entry step. The valid branch commits a rational coordinate
at the current index, then advances; the invalid branch terminates the
outer traversal without calling the rational finalizer. -/
def uniformCoordinateEntryStep : Com :=
  .seq readRationalEntrySymbols
    (.ite (.eq (.var "input.valid") (.lit 1))
      (.seq (finishAndStorePrice "circuit.coord")
        (.assign "vec.i"
          (.add (.var "vec.i") (.lit 1))))
      (.assign "vec.i"
        (.var "circuit.coord.count")))

/-- One fixed finite program for every threshold-coordinate count. The
count is a register set by the source-word header, not a Lean parameter
in the command syntax. -/
def uniformGuardedThresholdCoordinates : Com :=
  .seq (.assign "vec.i" (.lit 0))
    (.while
      (.lt (.var "vec.i")
        (.var "circuit.coord.count"))
      uniformCoordinateEntryStep)

/-- The automatic layout proves every variable and array address used
by the fixed program is allocated in its compiled word-RAM program. -/
def uniformCoordinateLayout :
    Lax808846Proofs.Compile.Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout
    uniformGuardedThresholdCoordinates

/-- The layout obligation for the actual fixed parser program is
settled by the pinned syntactic layout theorem. -/
theorem uniformGuardedThresholdCoordinates_layout_ok :
    Lax808846Proofs.Compile.Com.Ok uniformCoordinateLayout
      uniformGuardedThresholdCoordinates := by
  exact Lax109476Proofs.RamAutomaticLayout.layout_ok
    uniformGuardedThresholdCoordinates

/-- One accepted entry of the fixed program stores exactly the
public rational decoder's value and advances the mutable coordinate
index. This is the nontrivial positive branch used by the forthcoming
uniform outer-loop invariant. -/
theorem uniformCoordinateEntryStep_accepted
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
        Represents "circuit.coord" prices σ ∧
        σ.vars "vec.i" = i ∧
        σ.inp = bitWords (framedEntryBits symbols tail) ∧
        σ.vars "input.remaining" =
          (bitWords (framedEntryBits symbols tail)).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      uniformCoordinateEntryStep
      (fun σ τ =>
        Represents "circuit.coord"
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
  have hrepυ : Represents "circuit.coord" prices υ := by
    have harr : υ.arrs = σ.arrs :=
      hread.frame_arrs_eqOn (by decide)
    simpa [Represents, harr] using hrep
  have hindexυ : υ.vars "vec.i" = i := by
    rw [hread.frame_var "vec.i" (by decide)]
    exact hindex
  obtain ⟨θ, hfinish, hstored, hinpθ,
    hremainingθ, hvalidθ, houtθ⟩ :=
    finishAndStorePrice_spec B i "circuit.coord"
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
  have hcond :
      (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
        some true := by
    simpa [hvalidυ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ) (x := "input.valid")
          (by simpa only [hvalidυ] using
          (show 1 < B by omega)))
        (evalB_lit (by omega : 1 < B)))
  have hbranch : Run B
      (.ite (.eq (.var "input.valid") (.lit 1))
        (.seq (finishAndStorePrice "circuit.coord")
          (.assign "vec.i"
            (.add (.var "vec.i") (.lit 1))))
        (.assign "vec.i"
          (.var "circuit.coord.count")))
      υ τ
      ((36 * (entryDenominatorCode symbols).size + 69) +
        4 + 4) := by
    simpa [Cond.size, Expr.size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (Run.ite_true
        (d := .assign "vec.i"
          (.var "circuit.coord.count"))
        hcond (hfinish.seq hincrement))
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
  have hrun : Run B uniformCoordinateEntryStep
      σ τ (200 * symbols.length + 200) := by
    simpa [uniformCoordinateEntryStep] using
      (hread.seq hbranch).mono (by omega)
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
public coordinate count and preserves the coordinate array. The
rational finalizer is never called on this branch. -/
theorem uniformCoordinateEntryStep_rejected
    (B i count : ℕ) (prices : List ℚ)
    (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hcountB : count < B)
    (hreject :
      FairDivision.FE.parseRationalEntryPrefix bits = none) :
    Spec B
      (fun σ =>
        Represents "circuit.coord" prices σ ∧
        σ.vars "vec.i" = i ∧
        σ.vars "circuit.coord.count" = count ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      uniformCoordinateEntryStep
      (fun σ τ =>
        Represents "circuit.coord" prices τ ∧
        τ.vars "vec.i" = count ∧
        τ.vars "circuit.coord.count" = count ∧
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
  have hcountυ : υ.vars "circuit.coord.count" =
      count := by
    rw [hread.frame_var "circuit.coord.count"
      (by decide)]
    exact hcount
  have hOne : 1 < B := by
    have hPow : 2 ^ 1 ≤ 2 ^ (bits.length + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hcond :
      (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
        some false := by
    simpa [hvalidυ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ) (x := "input.valid")
          (by simpa only [hvalidυ] using
          (show 0 < B by omega)))
        (evalB_lit hOne))
  let τ := υ.setVar "vec.i" count
  have hassign : Run B
      (.assign "vec.i"
        (.var "circuit.coord.count"))
      υ τ 2 := by
    have heval : (Expr.var "circuit.coord.count").evalB B υ = some count := by
      simpa only [hcountυ] using
        (evalB_var (B := B) (σ := υ) (x := "circuit.coord.count")
          (by simpa only [hcountυ] using hcountB))
    exact Run.assign heval
  have hbranch : Run B
      (.ite (.eq (.var "input.valid") (.lit 1))
        (.seq (finishAndStorePrice "circuit.coord")
          (.assign "vec.i"
            (.add (.var "vec.i") (.lit 1))))
        (.assign "vec.i"
          (.var "circuit.coord.count")))
      υ τ 6 := by
    simpa [Cond.size, Expr.size] using
      (Run.ite_false
        (c := .seq (finishAndStorePrice
          "circuit.coord")
          (.assign "vec.i"
            (.add (.var "vec.i") (.lit 1))))
        hcond hassign)
  have hrun : Run B uniformCoordinateEntryStep
      σ τ (100 * bits.length + 140) := by
    simpa [uniformCoordinateEntryStep] using
      (hread.seq hbranch).mono (by omega)
  refine ⟨τ, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have harrRead : υ.arrs = σ.arrs :=
      hread.frame_arrs_eqOn (by decide)
    have harrAssign : τ.arrs = υ.arrs :=
      hassign.frame_arrs_eqOn (by decide)
    simpa [Represents, harrAssign, harrRead] using hrep
  · simp [τ, Env.setVar]
  · rw [hassign.frame_var "circuit.coord.count"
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

/-- The same fixed parser correctly performs zero iterations when the
public coordinate count is zero, preserving the entire input and
output tapes and the rational arrays. -/
theorem uniformGuardedThresholdCoordinates_zero_run
    (B : ℕ) (σ : Env)
    (hB : 0 < B)
    (hcount : σ.vars "circuit.coord.count" = 0) :
    ∃ τ,
      Run B uniformGuardedThresholdCoordinates σ τ 6 ∧
      τ.vars "vec.i" = 0 ∧
      τ.vars "circuit.coord.count" = 0 ∧
      τ.inp = σ.inp ∧
      τ.out = σ.out ∧
      τ.arrs = σ.arrs := by
  let υ := σ.setVar "vec.i" 0
  have hassign : Run B
      (.assign "vec.i" (.lit 0)) σ υ 2 := by
    simpa [υ] using
      (Run.assign (evalB_lit (B := B) (σ := σ) hB))
  have hi : υ.vars "vec.i" = 0 := by
    simp [υ, Env.setVar]
  have hcountυ : υ.vars "circuit.coord.count" = 0 := by
    rw [hassign.frame_var "circuit.coord.count"
      (by decide)]
    exact hcount
  have htest :
      (Cond.lt (.var "vec.i")
        (.var "circuit.coord.count")).evalB B υ =
        some false := by
    simpa [hi, hcountυ] using
      (evalB_condLt
        (evalB_var (B := B) (σ := υ) (x := "vec.i")
          (by simpa only [hi] using hB))
        (evalB_var (B := B) (σ := υ) (x := "circuit.coord.count")
          (by simpa only [hcountυ] using hB)))
  have hstop : Run B
      (.while (.lt (.var "vec.i")
        (.var "circuit.coord.count"))
        uniformCoordinateEntryStep) υ υ 4 := by
    simpa [Cond.size, Expr.size] using
      (Run.while_false
        (c := uniformCoordinateEntryStep) htest)
  refine ⟨υ, ?_, hi, hcountυ, ?_, ?_, ?_⟩
  · simpa [uniformGuardedThresholdCoordinates] using
      hassign.seq hstop
  · exact hassign.frame_inp (by decide)
  · exact hassign.out_eq (by decide)
  · exact hassign.frame_arrs_eqOn (by decide)

/-- The fixed outer while loop has the same all-word trace semantics as
the public `N`-entry rational parser. The program text is independent
of `count`; the proof parameter only measures its execution. -/
theorem uniformCoordinateLoop_spec
    (B i count : ℕ) (prices : List ℚ)
    (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hpricesB : prices.length < B)
    (hspace : i + count ≤ prices.length) :
    Spec B
      (fun σ =>
        Represents "circuit.coord" prices σ ∧
        σ.vars "vec.i" = i ∧
        σ.vars "circuit.coord.count" = i + count ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (.while (.lt (.var "vec.i")
        (.var "circuit.coord.count"))
        uniformCoordinateEntryStep)
      (fun σ τ =>
        (match decodeEntryTrace count bits with
        | none =>
            τ.inp = [] ∧
            τ.vars "input.remaining" = 0 ∧
            τ.vars "input.valid" = 0
        | some trace =>
            Represents "circuit.coord"
              (overwritePrices prices i
                (trace.symbols.map
                  decodeRationalSymbolsDirect)) τ ∧
            τ.inp = bitWords trace.rest ∧
            τ.vars "input.remaining" =
              (bitWords trace.rest).length ∧
            τ.vars "input.valid" = 1) ∧
        τ.vars "vec.i" = i + count ∧
        τ.vars "circuit.coord.count" = i + count ∧
        τ.out = σ.out)
      (250 * bits.length + 300 * count + 10) := by
  induction count generalizing i prices bits with
  | zero =>
      intro σ ⟨hrep, hindex, hcount,
        hinp, hremaining, hvalid, _⟩
      have hiB : i < B := by omega
      have hcond :
          (Cond.lt (.var "vec.i")
            (.var "circuit.coord.count")).evalB B σ =
              some false := by
        simpa [hindex, hcount] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ) (x := "vec.i")
          (by simpa only [hindex] using hiB))
            (evalB_var (B := B) (σ := σ) (x := "circuit.coord.count")
          (by simpa only [hcount, Nat.add_zero] using hiB)))
      have hstop : Run B
          (.while (.lt (.var "vec.i")
            (.var "circuit.coord.count"))
            uniformCoordinateEntryStep)
          σ σ 4 := by
        simpa [Cond.size, Expr.size] using
          (Run.while_false
            (c := uniformCoordinateEntryStep) hcond)
      refine ⟨σ, hstop.mono (by omega), ?_, ?_, ?_, rfl⟩
      · simpa [decodeEntryTrace, overwritePrices] using
          (show Represents "circuit.coord" prices σ ∧
            σ.inp = bitWords bits ∧
            σ.vars "input.remaining" =
              (bitWords bits).length ∧
            σ.vars "input.valid" = 1 from
            ⟨hrep, hinp, hremaining, hvalid⟩)
      · simpa using hindex
      · simpa using hcount
  | succ count ih =>
      intro σ ⟨hrep, hindex, hcount,
        hinp, hremaining, hvalid, hbounded⟩
      have hiB : i < B := by omega
      have htotalB : i + (count + 1) < B := by omega
      have hcond :
          (Cond.lt (.var "vec.i")
            (.var "circuit.coord.count")).evalB B σ =
              some true := by
        have hlt : i < i + (count + 1) := by omega
        simpa [hindex, hcount, hlt] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ) (x := "vec.i")
          (by simpa only [hindex] using hiB))
            (evalB_var (B := B) (σ := σ) (x := "circuit.coord.count")
          (by simpa only [hcount] using htotalB)))
      cases hfirst :
          FairDivision.FE.parseRationalEntryPrefix bits with
      | none =>
          obtain ⟨υ, hstep, _, hiυ, hcountυ,
            hinpυ, hremainingυ, hvalidυ, houtυ⟩ :=
            uniformCoordinateEntryStep_rejected
              B i (i + (count + 1)) prices bits
              hB htotalB hfirst σ
              ⟨hrep, hindex, hcount, hinp,
                hremaining, hvalid, hbounded⟩
          have hfalse :
              (Cond.lt (.var "vec.i")
                (.var "circuit.coord.count")).evalB B υ =
                  some false := by
            simpa [hiυ, hcountυ] using
              (evalB_condLt
                (evalB_var (B := B) (σ := υ) (x := "vec.i")
          (by simpa only [hiυ] using
                  htotalB))
                (evalB_var (B := B) (σ := υ) (x := "circuit.coord.count")
          (by simpa only [hcountυ] using
                  htotalB)))
          have hstop : Run B
              (.while (.lt (.var "vec.i")
                (.var "circuit.coord.count"))
                uniformCoordinateEntryStep)
              υ υ 4 := by
            simpa [Cond.size, Expr.size] using
              (Run.while_false
                (c := uniformCoordinateEntryStep)
                hfalse)
          obtain ⟨ks, hks, hbsStep⟩ := hstep
          obtain ⟨kt, hkt, hbsStop⟩ := hstop
          have hwhole : Run B
              (.while (.lt (.var "vec.i")
                (.var "circuit.coord.count"))
                uniformCoordinateEntryStep)
              σ υ
              (250 * bits.length +
                300 * (count + 1) + 10) :=
            ⟨4 + ks + kt, by omega,
              .while_true hcond hbsStep hbsStop⟩
          refine ⟨υ, hwhole, ?_, hiυ, hcountυ,
            houtυ⟩
          simpa [decodeEntryTrace, hfirst] using
            (show υ.inp = [] ∧
              υ.vars "input.remaining" = 0 ∧
              υ.vars "input.valid" = 0 from
              ⟨hinpυ, hremainingυ, hvalidυ⟩)
      | some pair =>
          rcases pair with ⟨symbols, tail⟩
          have hshape :=
            parseRationalEntryPrefix_success_shape
              bits symbols tail hfirst
          have hframed : bits =
              framedEntryBits symbols tail := by
            simpa [framedEntryBits] using hshape
          have hentryPower :
              2 ^ ((framedEntryBits symbols tail).length + 1)
                < B := by
            simpa [hframed] using hB
          obtain ⟨hentryLen, htracks⟩ :=
            entryBoundsOfWholeWord
              B symbols tail hentryPower
          have hi : i < prices.length := by omega
          have hSmall : 2 < B := by
            have hLength : 2 ≤ (framedEntryBits symbols tail).length + 1 := by
              rw [framedEntryBits_length]
              omega
            have hPower : 2 ^ 2 ≤ 2 ^ ((framedEntryBits symbols tail).length + 1) :=
              Nat.pow_le_pow_right (by decide) hLength
            exact (by decide : 2 < 2 ^ 2).trans_le (hPower.trans hentryPower.le)
          obtain ⟨υ, hstep, hrepυ, hiυ,
            hinpυ, hremainingυ, hvalidυ, houtυ⟩ :=
            uniformCoordinateEntryStep_accepted
              B i prices symbols tail hi
              (by omega) hSmall
              hentryLen htracks σ
              ⟨hrep, hindex,
                by simpa [hframed] using hinp,
                by simpa [hframed] using hremaining,
                hvalid, hbounded⟩
          have hcountυ : υ.vars "circuit.coord.count" =
              (i + 1) + count := by
            rw [hstep.frame_var "circuit.coord.count"
              (by decide)]
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcount
          have htailPower :
              2 ^ (tail.length + 1) < B := by
            have hlen : tail.length ≤ bits.length := by
              rw [hframed, framedEntryBits_length]
              omega
            exact (Nat.pow_le_pow_right
              (by decide) (by omega)).trans_lt hB
          have hspaceTail :
              (i + 1) + count ≤
                (prices.set i
                  (decodeRationalSymbolsDirect symbols)).length := by
            simp only [List.length_set]
            omega
          obtain ⟨τ, hrest, hresult,
            hiτ, hcountτ, houtτ⟩ :=
            ih (i + 1)
              (prices.set i
                (decodeRationalSymbolsDirect symbols))
              tail htailPower
              (by simpa using hpricesB)
              hspaceTail υ
              ⟨hrepυ, hiυ, hcountυ,
                hinpυ, hremainingυ, hvalidυ,
                hstep.inpBounded hbounded⟩
          obtain ⟨ks, hks, hbsStep⟩ := hstep
          obtain ⟨kr, hkr, hbsRest⟩ := hrest
          have hlen :
              symbols.length + tail.length ≤
                bits.length := by
            rw [hframed, framedEntryBits_length]
            omega
          have hwhole : Run B
              (.while (.lt (.var "vec.i")
                (.var "circuit.coord.count"))
                uniformCoordinateEntryStep)
              σ τ
              (250 * bits.length +
                300 * (count + 1) + 10) :=
            ⟨4 + ks + kr, by omega,
              .while_true hcond hbsStep hbsRest⟩
          refine ⟨τ, hwhole, ?_, ?_, ?_, ?_⟩
          · cases hTail : decodeEntryTrace count tail <;>
              simpa [decodeEntryTrace, hfirst, hTail, overwritePrices] using hresult
          · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hiτ
          · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcountτ
          · exact houtτ.trans houtυ

/-- The uniform fixed command replaces the count-unrolled guarded
coordinate parser on every Boolean answer word. A malformed record
sets the validity flag to zero; a complete prefix stores exactly the
public rational list and leaves its suffix on the input tape. -/
theorem uniformGuardedThresholdCoordinates_spec
    (B N : ℕ) (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hN : N < B) :
    Spec B
      (fun σ =>
        Represents "circuit.coord"
          (List.replicate N 0) σ ∧
        σ.vars "circuit.coord.count" = N ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      uniformGuardedThresholdCoordinates
      (fun σ τ =>
        (match decodeEntryTrace N bits with
        | none =>
            τ.inp = [] ∧
            τ.vars "input.remaining" = 0 ∧
            τ.vars "input.valid" = 0
        | some trace =>
            Represents "circuit.coord"
              (trace.symbols.map
                decodeRationalSymbolsDirect) τ ∧
            τ.inp = bitWords trace.rest ∧
            τ.vars "input.remaining" =
              (bitWords trace.rest).length ∧
            τ.vars "input.valid" = 1) ∧
        τ.out = σ.out)
      (250 * bits.length + 300 * N + 12) := by
  intro σ ⟨hrep, hcount, hinp,
    hremaining, hvalid, hbounded⟩
  let υ := σ.setVar "vec.i" 0
  have hassign : Run B
      (.assign "vec.i" (.lit 0)) σ υ 2 := by
    simpa [υ] using
      (Run.assign
        (evalB_lit (B := B) (σ := σ)
          (by omega : 0 < B)))
  have hrepυ : Represents "circuit.coord"
      (List.replicate N 0) υ := by
    have harr : υ.arrs = σ.arrs :=
      hassign.frame_arrs_eqOn (by decide)
    simpa [Represents, harr] using hrep
  have hcountυ : υ.vars "circuit.coord.count" =
      0 + N := by
    rw [hassign.frame_var "circuit.coord.count"
      (by decide)]
    simpa using hcount
  have hiυ : υ.vars "vec.i" = 0 := by
    simp [υ, Env.setVar]
  have hinpυ : υ.inp = bitWords bits := by
    rw [hassign.frame_inp (by decide)]
    exact hinp
  have hremainingυ : υ.vars "input.remaining" =
      (bitWords bits).length := by
    rw [hassign.frame_var "input.remaining"
      (by decide)]
    exact hremaining
  have hvalidυ : υ.vars "input.valid" = 1 := by
    rw [hassign.frame_var "input.valid"
      (by decide)]
    exact hvalid
  obtain ⟨τ, hloop, hresult, _, _, houtτ⟩ :=
    uniformCoordinateLoop_spec
      B 0 N (List.replicate N 0) bits
      hB (by simpa using hN)
      (by simp) υ
      ⟨hrepυ, hiυ, hcountυ, hinpυ,
        hremainingυ, hvalidυ,
        hassign.inpBounded hbounded⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · exact (hassign.seq hloop).mono (by omega)
  · cases htrace : decodeEntryTrace N bits with
    | none => simpa [htrace] using hresult
    | some trace =>
        have hcountTrace : trace.symbols.length = N :=
          decodeEntryTrace_count N bits trace htrace
        have hlist : List.replicate N (0 : ℚ) =
            List.replicate
              (trace.symbols.map
                decodeRationalSymbolsDirect).length 0 := by
          simp [hcountTrace]
        simp only [htrace] at hresult ⊢
        have hOverwrite : overwritePrices (List.replicate N 0) 0
            (trace.symbols.map decodeRationalSymbolsDirect) =
              trace.symbols.map decodeRationalSymbolsDirect := by
          rw [hlist]
          exact overwritePrices_zeroArray _
        simpa only [hOverwrite] using hresult
  · rw [houtτ, hassign.out_eq (by decide)]

end CircuitUniformCoordinateRAM
end FairDivision.FE.Hardness
