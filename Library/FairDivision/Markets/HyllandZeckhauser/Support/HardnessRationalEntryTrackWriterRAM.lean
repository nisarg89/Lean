import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRationalTaggedEncodingBridge

/-!
# Costed public FE rational-entry output from binary field registers

The numerator zigzag and positive denominator are assumed already present
as bounded RAM words. This fixed command writes the exact public Boolean
rational-entry code on the natural-word IMP+ output tape. Preparing the
zigzag numerator from a signed reduced rational is a separate arithmetic
leaf.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalEntryTrackWriterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open RationalTaggedBitLoopRAM LiteralBitEmitterRAM

/-- Two tagged binary tracks followed by the entry terminator. -/
def emitRationalEntryTracks : Com :=
  .seq (emitTaggedBinaryBits false)
    (.seq (.assign "hdr.v" (.var "rat.d"))
      (.seq (emitTaggedBinaryBits true) (.write (.lit 0))))

/-- Exact public FE rational-entry output and a linear bound in the two
binary field lengths. -/
theorem emitRationalEntryTracks_spec
    (B : ℕ) (q : ℚ)
    (hB : 2 < B)
    (hzigzag : Equiv.intEquivNat q.num < B)
    (hden : q.den < B) :
    Spec B
      (fun σ =>
        σ.vars "hdr.v" = Equiv.intEquivNat q.num ∧
        σ.vars "rat.d" = q.den)
      emitRationalEntryTracks
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalEntryBits q))
      (23 * ((Equiv.intEquivNat q.num).size + q.den.size) + 12) := by
  intro σ ⟨hσnum, hσden⟩
  obtain ⟨υ, hnum, hnumOut, hnumZero⟩ :=
    emitTaggedBinaryBits_spec B (Equiv.intEquivNat q.num)
      false hB hzigzag σ hσnum
  have hυden : υ.vars "rat.d" = q.den := by
    rw [hnum.frame_var "rat.d" (by decide)]
    exact hσden
  have hdEval : (Expr.var "rat.d").evalB B υ = some q.den := by
    simpa only [hυden] using
      (evalB_var (B := B) (σ := υ) (x := "rat.d")
        (by simpa [hυden] using hden))
  let θ := υ.setVar "hdr.v" q.den
  have hassign : Run B (.assign "hdr.v" (.var "rat.d"))
      υ θ 2 := by
    simpa [θ, Expr.size] using Run.assign hdEval
  obtain ⟨ρ, hdenRun, hdenOut, hdenZero⟩ :=
    emitTaggedBinaryBits_spec B q.den true hB hden
      θ (by simp [θ])
  let τ : Env := { ρ with out := ρ.out ++ [0] }
  have hwrite : Run B (.write (.lit 0)) ρ τ 2 := by
    simpa [τ, Expr.size] using
      (Run.write (evalB_lit (B := B) (σ := ρ)
        (by omega : 0 < B)))
  refine ⟨τ, ?_, ?_⟩
  · simpa [emitRationalEntryTracks] using
      (hnum.seq (hassign.seq (hdenRun.seq hwrite))).mono
        (K':=23*((Equiv.intEquivNat q.num).size+q.den.size)+12) (by omega)
  · calc
      τ.out = ρ.out ++ [0] := rfl
      _ = θ.out ++ taggedBitWords true q.den.bits ++ [0] := by
        rw [hdenOut]
      _ = σ.out ++ taggedBitWords false
            (Equiv.intEquivNat q.num).bits ++
          taggedBitWords true q.den.bits ++ [0] := by
        rw [show θ.out = υ.out from rfl, hnumOut]
      _ = σ.out ++ bitWords
            (FairDivision.FE.rationalEntryBits q) := by
        rw [rationalEntryBitWords_eq_tagged]
        simp only [List.append_assoc]

end RationalEntryTrackWriterRAM
end FairDivision.FE.Hardness
