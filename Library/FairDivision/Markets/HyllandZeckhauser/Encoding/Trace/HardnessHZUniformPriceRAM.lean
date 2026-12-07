import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZUniformPriceStepRAM
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceTableRAM
import Lax109476Proofs.RamAutomaticLayout

/-!
# Fixed-program HZ price-entry scan

The earlier guarded HZ price parser recursively unrolls once per
market good. This replacement is one closed IMP+ command. Its mutable
`vec.i` index and `hz.price.count` bound are numeric registers, so the
same program text scans every market size. At a malformed entry it
sets the index to the count and leaves `input.valid = 0`; the caller's
output guard then emits the empty default.

The program and its automatic compiler layout are concrete. Its
all-word trace equivalence and polynomial physical-time theorem are
still to be proved before it can replace the unrolled parser in the
TM2 witness. No such theorem is assumed or asserted here.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZUniformPriceRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM HZTaggedSymbolInputRAM
open HZTaggedEntryLoopRAM HZPriceEntryRAM
open HZEntryTrace HZPriceTableRAM
open HZGuardedPriceEntryRAM

/-- The automatic layout proves every variable and array address used
by the fixed program is allocated in its compiled word-RAM program. -/
def uniformHZPriceLayout :
    Lax808846Proofs.Compile.Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout
    uniformGuardedHZPrices

/-- The layout obligation for the actual fixed parser program is
settled by the pinned syntactic layout theorem. -/
theorem uniformGuardedHZPrices_layout_ok :
    Lax808846Proofs.Compile.Com.Ok uniformHZPriceLayout
      uniformGuardedHZPrices := by
  exact Lax109476Proofs.RamAutomaticLayout.layout_ok
    uniformGuardedHZPrices

/-- The same fixed parser correctly performs zero iterations when the
public price count is zero, preserving the entire input and
output tapes and the rational arrays. -/
theorem uniformGuardedHZPrices_zero_run
    (B : ℕ) (σ : Env)
    (hB : 0 < B)
    (hcount : σ.vars "hz.price.count" = 0) :
    ∃ τ,
      Run B uniformGuardedHZPrices σ τ 6 ∧
      τ.vars "vec.i" = 0 ∧
      τ.vars "hz.price.count" = 0 ∧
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
  have hcountυ : υ.vars "hz.price.count" = 0 := by
    rw [hassign.frame_var "hz.price.count"
      (by decide)]
    exact hcount
  have htest :
      (Cond.lt (.var "vec.i")
        (.var "hz.price.count")).evalB B υ =
        some false := by
    simpa [hi, hcountυ] using
      (evalB_condLt
        (evalB_var (B := B) (σ := υ) (x := "vec.i")
          (by simpa [hi] using hB))
        (evalB_var (B := B) (σ := υ) (x := "hz.price.count")
          (by simpa [hcountυ] using hB)))
  have hstop : Run B
      (.while (.lt (.var "vec.i")
        (.var "hz.price.count"))
        uniformHZPriceEntryStep) υ υ 4 := by
    simpa [Cond.size, Expr.size] using
      (Run.while_false
        (c := uniformHZPriceEntryStep) htest)
  refine ⟨υ, ?_, hi, hcountυ, ?_, ?_, ?_⟩
  · simpa [uniformGuardedHZPrices] using
      hassign.seq hstop
  · exact hassign.frame_inp (by decide)
  · exact hassign.out_eq (by decide)
  · exact hassign.frame_arrs_eqOn (by decide)

/-- The fixed outer while loop has the same all-word trace semantics as
the public `N`-price rational parser. The program text is independent
of `count`; the proof parameter only measures its execution. -/
theorem uniformHZPriceLoop_spec
    (B i count : ℕ) (prices : List ℚ)
    (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hpricesB : prices.length < B)
    (hspace : i + count ≤ prices.length) :
    Spec B
      (fun σ =>
        Represents "hz.price" prices σ ∧
        σ.vars "vec.i" = i ∧
        σ.vars "hz.price.count" = i + count ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (.while (.lt (.var "vec.i")
        (.var "hz.price.count"))
        uniformHZPriceEntryStep)
      (fun σ τ =>
        (match decodeEntryTrace count bits with
        | none =>
            τ.inp = [] ∧
            τ.vars "input.remaining" = 0 ∧
            τ.vars "input.valid" = 0
        | some trace =>
            Represents "hz.price"
              (overwritePrices prices i
                (trace.symbols.map
                  decodeRationalSymbolsDirect)) τ ∧
            τ.inp = bitWords trace.rest ∧
            τ.vars "input.remaining" =
              (bitWords trace.rest).length ∧
            τ.vars "input.valid" = 1) ∧
        τ.vars "vec.i" = i + count ∧
        τ.vars "hz.price.count" = i + count ∧
        τ.out = σ.out)
      (250 * bits.length + 300 * count + 10) := by
  induction count generalizing i prices bits with
  | zero =>
      intro σ ⟨hrep, hindex, hcount,
        hinp, hremaining, hvalid, _⟩
      have hiB : i < B := by omega
      have hcond :
          (Cond.lt (.var "vec.i")
            (.var "hz.price.count")).evalB B σ =
              some false := by
        simpa [hindex, hcount] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ) (x := "vec.i")
              (by simpa [hindex] using hiB))
            (evalB_var (B := B) (σ := σ) (x := "hz.price.count")
              (by simpa [hcount] using hiB)))
      have hstop : Run B
          (.while (.lt (.var "vec.i")
            (.var "hz.price.count"))
            uniformHZPriceEntryStep)
          σ σ 4 := by
        simpa [Cond.size, Expr.size] using
          (Run.while_false
            (c := uniformHZPriceEntryStep) hcond)
      refine ⟨σ, hstop.mono (by omega), ?_, ?_, ?_, rfl⟩
      · simpa [decodeEntryTrace, overwritePrices] using
          (show Represents "hz.price" prices σ ∧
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
      have hTwo : 2 ≤ 2 ^ (bits.length + 1) := by
        have hPositive : 0 < 2 ^ bits.length := by positivity
        rw [pow_succ]
        omega
      have hSmall : 2 < B := hTwo.trans_lt hB
      have hiB : i < B := by omega
      have htotalB : i + (count + 1) < B := by omega
      have hcond :
          (Cond.lt (.var "vec.i")
            (.var "hz.price.count")).evalB B σ =
              some true := by
        have hlt : i < i + (count + 1) := by omega
        simpa [hindex, hcount, hlt] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ) (x := "vec.i")
              (by simpa [hindex] using hiB))
            (evalB_var (B := B) (σ := σ) (x := "hz.price.count")
              (by simpa [hcount] using htotalB)))
      cases hfirst :
          FairDivision.FE.parseRationalEntryPrefix bits with
      | none =>
          obtain ⟨υ, hstep, _, hiυ, hcountυ,
            hinpυ, hremainingυ, hvalidυ, houtυ⟩ :=
            uniformHZPriceEntryStep_rejected
              B i (i + (count + 1)) prices bits
              hB htotalB hfirst σ
              ⟨hrep, hindex, hcount, hinp,
                hremaining, hvalid, hbounded⟩
          have hfalse :
              (Cond.lt (.var "vec.i")
                (.var "hz.price.count")).evalB B υ =
                  some false := by
            simpa [hiυ, hcountυ] using
              (evalB_condLt
                (evalB_var (B := B) (σ := υ) (x := "vec.i")
                  (by simpa [hiυ] using htotalB))
                (evalB_var (B := B) (σ := υ) (x := "hz.price.count")
                  (by simpa [hcountυ] using htotalB)))
          have hstop : Run B
              (.while (.lt (.var "vec.i")
                (.var "hz.price.count"))
                uniformHZPriceEntryStep)
              υ υ 4 := by
            simpa [Cond.size, Expr.size] using
              (Run.while_false
                (c := uniformHZPriceEntryStep)
                hfalse)
          obtain ⟨ks, hks, hbsStep⟩ := hstep
          obtain ⟨kt, hkt, hbsStop⟩ := hstop
          have hwhole : Run B
              (.while (.lt (.var "vec.i")
                (.var "hz.price.count"))
                uniformHZPriceEntryStep)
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
          obtain ⟨υ, hstep, hrepυ, hiυ,
            hinpυ, hremainingυ, hvalidυ, houtυ⟩ :=
            uniformHZPriceEntryStep_accepted
              B i prices symbols tail hi
              (by omega) (by omega)
              hentryLen htracks σ
              ⟨hrep, hindex,
                by simpa [hframed] using hinp,
                by simpa [hframed] using hremaining,
                hvalid, hbounded⟩
          have hcountυ : υ.vars "hz.price.count" =
              (i + 1) + count := by
            rw [hstep.frame_var "hz.price.count"
              (by decide)]
            omega
          have htailPower :
              2 ^ (tail.length + 1) < B := by
            have hlen : tail.length ≤ bits.length := by
              rw [hframed, framedEntryBits_length]
              omega
            exact (Nat.pow_le_pow_right
              (by decide : 0 < 2) (by omega)).trans_lt hB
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
                (.var "hz.price.count"))
                uniformHZPriceEntryStep)
              σ τ
              (250 * bits.length +
                300 * (count + 1) + 10) :=
            ⟨4 + ks + kr, by omega,
              .while_true hcond hbsStep hbsRest⟩
          refine ⟨τ, hwhole, ?_, ?_, ?_, ?_⟩
          · cases htrace : decodeEntryTrace count tail <;>
              simpa [decodeEntryTrace, hfirst, htrace,
                overwritePrices] using hresult
          · omega
          · omega
          · exact houtτ.trans houtυ

/-- The uniform fixed command replaces the count-unrolled guarded
HZ price parser on every Boolean answer word. A malformed record
sets the validity flag to zero; a complete prefix stores exactly the
public rational list and leaves its suffix on the input tape. -/
theorem uniformGuardedHZPrices_spec
    (B N : ℕ) (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hN : N < B) :
    Spec B
      (fun σ =>
        Represents "hz.price"
          (List.replicate N 0) σ ∧
        σ.vars "hz.price.count" = N ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      uniformGuardedHZPrices
      (fun σ τ =>
        (match decodeEntryTrace N bits with
        | none =>
            τ.inp = [] ∧
            τ.vars "input.remaining" = 0 ∧
            τ.vars "input.valid" = 0
        | some trace =>
            Represents "hz.price"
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
  have hrepυ : Represents "hz.price"
      (List.replicate N 0) υ := by
    have harr : υ.arrs = σ.arrs :=
      hassign.frame_arrs_eqOn (by decide)
    simpa [Represents, harr] using hrep
  have hcountυ : υ.vars "hz.price.count" =
      0 + N := by
    rw [hassign.frame_var "hz.price.count"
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
    uniformHZPriceLoop_spec
      B 0 N (List.replicate N 0) bits
      hB (by simpa using hN)
      (by simp) υ
      ⟨hrepυ, hiυ, hcountυ, hinpυ,
        hremainingυ, hvalidυ,
        hassign.inpBounded hbounded⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa only [uniformGuardedHZPrices] using
      (hassign.seq hloop).mono
        (show 2 + (250 * bits.length + 300 * N + 10) ≤
          250 * bits.length + 300 * N + 12 by omega)
  · cases htrace : decodeEntryTrace N bits with
    | none => simpa [htrace] using hresult
    | some trace =>
        have hcountTrace : trace.symbols.length = N :=
          decodeEntryTrace_count N bits trace htrace
        have hwrite : overwritePrices
            (List.replicate N (0 : ℚ)) 0
            (trace.symbols.map decodeRationalSymbolsDirect) =
              trace.symbols.map decodeRationalSymbolsDirect := by
          simpa only [List.length_map, hcountTrace] using
            overwritePrices_zeroArray
              (trace.symbols.map decodeRationalSymbolsDirect)
        simpa only [htrace, hwrite] using hresult
  · rw [houtτ, hassign.out_eq (by decide)]

end HZUniformPriceRAM
end FairDivision.FE.Hardness
