import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitCompareRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitValueWriterRAM

/-!
# One complete physical threshold-to-circuit value classification

The two rational comparisons put the lower result in `circuit.low` and
the upper result in `cmp.le`. A fixed three-branch writer emits the
corresponding legal two-bit Pure-Circuit record. This is the exact
per-original-wire body for the later counted postprocessor.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitClassifyAndEmitRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open LiteralBitEmitterRAM CircuitCompareRAM

/-- Emit the two-bit value selected by the saved comparison flags. -/
def emitFromFlags : Com :=
  .ite (.eq (.var "circuit.low") (.lit 1))
    (emitLiteralBits (pureValueBits .zero))
    (.ite (.eq (.var "cmp.le") (.lit 1))
      (emitLiteralBits (pureValueBits .one))
      (emitLiteralBits (pureValueBits .garbage)))

/-- Both comparison flags are natural Booleans, so the nested physical
branches emit exactly the selected public value record. -/
theorem emitFromFlags_spec
    (B low high : ℕ) (hB : 1 < B)
    (hlow : low ≤ 1) (hhigh : high ≤ 1) :
    Spec B
      (fun σ => σ.vars "circuit.low" = low ∧
        σ.vars "cmp.le" = high)
      emitFromFlags
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (pureValueBits
            (if low = 1 then PureValue.zero
              else if high = 1 then PureValue.one
              else PureValue.garbage)))
      30 := by
  intro σ ⟨hσlow, hσhigh⟩
  have hlowB : σ.vars "circuit.low" < B := by
    rw [hσlow]
    omega
  have hhighB : σ.vars "cmp.le" < B := by
    rw [hσhigh]
    omega
  have houter :
      (Cond.eq (.var "circuit.low") (.lit 1)).evalB B σ =
        some (low == 1) := by
    simpa [hσlow] using
      (evalB_condEq
        (evalB_var (B := B) (σ := σ)
          (x := "circuit.low") hlowB)
        (evalB_lit (B := B) (σ := σ) hB))
  by_cases hlowOne : low = 1
  · have htrue :
        (Cond.eq (.var "circuit.low") (.lit 1)).evalB B σ =
          some true := by simpa [hlowOne] using houter
    obtain ⟨τ, hwrite, hout⟩ :=
      emitLiteralBits_run B hB (pureValueBits .zero) σ
    refine ⟨τ, ?_, ?_⟩
    · simpa [emitFromFlags, Cond.size,
        pureValueBits] using
        (Run.ite_true
          (d := .ite (.eq (.var "cmp.le") (.lit 1))
            (emitLiteralBits (pureValueBits .one))
            (emitLiteralBits (pureValueBits .garbage)))
          htrue hwrite).mono (by
            simp [pureValueBits, Cond.size])
    · simpa [hlowOne] using hout
  · have hfalse :
        (Cond.eq (.var "circuit.low") (.lit 1)).evalB B σ =
          some false := by simpa [hlowOne] using houter
    have hinnerCond :
        (Cond.eq (.var "cmp.le") (.lit 1)).evalB B σ =
          some (high == 1) := by
      simpa [hσhigh] using
        (evalB_condEq
          (evalB_var (B := B) (σ := σ)
            (x := "cmp.le") hhighB)
          (evalB_lit (B := B) (σ := σ) hB))
    by_cases hhighOne : high = 1
    · have hinnerTrue :
          (Cond.eq (.var "cmp.le") (.lit 1)).evalB B σ =
            some true := by simpa [hhighOne] using hinnerCond
      obtain ⟨τ, hwrite, hout⟩ :=
        emitLiteralBits_run B hB (pureValueBits .one) σ
      have hinner : Run B
          (.ite (.eq (.var "cmp.le") (.lit 1))
            (emitLiteralBits (pureValueBits .one))
            (emitLiteralBits (pureValueBits .garbage)))
          σ τ 20 := by
        exact (Run.ite_true
          (d := emitLiteralBits (pureValueBits .garbage))
          hinnerTrue hwrite).mono (by
            simp [pureValueBits, Cond.size])
      refine ⟨τ, ?_, ?_⟩
      · exact (Run.ite_false
          (c := emitLiteralBits (pureValueBits .zero))
          hfalse hinner).mono (by
            simp [Cond.size])
      · simpa [hlowOne, hhighOne] using hout
    · have hinnerFalse :
          (Cond.eq (.var "cmp.le") (.lit 1)).evalB B σ =
            some false := by simpa [hhighOne] using hinnerCond
      obtain ⟨τ, hwrite, hout⟩ :=
        emitLiteralBits_run B hB (pureValueBits .garbage) σ
      have hinner : Run B
          (.ite (.eq (.var "cmp.le") (.lit 1))
            (emitLiteralBits (pureValueBits .one))
            (emitLiteralBits (pureValueBits .garbage)))
          σ τ 20 := by
        exact (Run.ite_false
          (c := emitLiteralBits (pureValueBits .one))
          hinnerFalse hwrite).mono (by
            simp [pureValueBits, Cond.size])
      refine ⟨τ, ?_, ?_⟩
      · exact (Run.ite_false
          (c := emitLiteralBits (pureValueBits .zero))
          hfalse hinner).mono (by
            simp [Cond.size])
      · simpa [hlowOne, hhighOne] using hout

/-- Rational comparison followed by the exact public two-bit writer. -/
def classifyAndEmit : Com :=
  .seq compareBothThresholds emitFromFlags

/-- One original threshold coordinate is physically classified and
written in a constant number of IMP+ instructions. -/
theorem classifyAndEmit_spec
    (B M : ℕ) (q κ : ℚ)
    (hB : 2 * M ^ 2 + 3 < B)
    (hq : Height q M) (hκ : Height κ M)
    (hupper : Height ((1 : ℚ) - κ) M) :
    Spec B
      (fun σ =>
        FractionOutput q σ ∧
        Value "threshold.kappa" κ σ ∧
        Value "threshold.upper" (1 - κ) σ)
      classifyAndEmit
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (pureValueBits (thresholdDecodeRational κ q)))
      136 := by
  have h1 : 1 < B := by nlinarith
  intro σ hpre
  obtain ⟨υ, hcompare, hlowFlag, hhighFlag,
    hlowBound, hhighBound⟩ :=
    compareBothThresholds_spec B M q κ hB hq hκ
      hupper σ hpre
  obtain ⟨τ, hwrite, hout⟩ :=
    emitFromFlags_spec B
      (υ.vars "circuit.low") (υ.vars "cmp.le")
      h1 hlowBound hhighBound υ ⟨rfl, rfl⟩
  have hunchanged : υ.out = σ.out :=
    hcompare.out_eq (by decide)
  refine ⟨τ, ?_, ?_⟩
  · simpa [classifyAndEmit] using hcompare.seq hwrite
  · change τ.out = σ.out ++ bitWords (pureValueBits (thresholdDecodeRational κ q))
    rw [hout, hunchanged,
      value_of_comparison_flags q κ
        (υ.vars "circuit.low") (υ.vars "cmp.le")
        hlowFlag hhighFlag]

end CircuitClassifyAndEmitRAM
end FairDivision.FE.Hardness
