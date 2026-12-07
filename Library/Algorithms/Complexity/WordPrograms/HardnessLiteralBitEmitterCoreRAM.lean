import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-! Generic literal Boolean-to-natural emission, with its unchanged exact
counted proof. The market-entry facade retains its original constant codes. -/

set_option autoImplicit false
namespace FairDivision.FE.Hardness
namespace LiteralBitEmitterRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The one-word representation of a Boolean bit on the IMP+ output tape. -/
def bitWord (b : Bool) : ℕ := if b then 1 else 0

/-- The natural-number tape corresponding exactly to a Boolean bitstream. -/
def bitWords (bits : List Bool) : List ℕ := bits.map bitWord

/-- A fixed straight-line program writing a literal bit string. -/
def emitLiteralBits : List Bool → Com
  | [] => .skip
  | b :: rest => .seq (.write (.lit (bitWord b))) (emitLiteralBits rest)

/-- Every literal-bit program terminates at exact linear cost and appends
the expected words to the output tape. -/
theorem emitLiteralBits_run
    (B : ℕ) (hB : 1 < B) (bits : List Bool) (σ : Env) :
    ∃ τ, Run B (emitLiteralBits bits) σ τ
        (2 * bits.length + 1) ∧
      τ.out = σ.out ++ bitWords bits := by
  induction bits generalizing σ with
  | nil =>
      refine ⟨σ, ?_, ?_⟩
      · simpa [emitLiteralBits] using
          (Run.skip (B := B) (σ := σ))
      · simp [bitWords]
  | cons b rest ih =>
      have hbB : bitWord b < B := by
        cases b <;> simp [bitWord] <;> omega
      let υ : Env := { σ with out := σ.out ++ [bitWord b] }
      have hwrite : Run B (.write (.lit (bitWord b))) σ υ 2 := by
        simpa [υ, Expr.size] using
          (Run.write (evalB_lit (B := B) (σ := σ) hbB))
      obtain ⟨τ, htail, hout⟩ := ih υ
      refine ⟨τ, ?_, ?_⟩
      · have hcost : 2 + (2 * rest.length + 1) =
            2 * (b :: rest).length + 1 := by
          simp only [List.length_cons]
          omega
        simpa only [emitLiteralBits, hcost] using
          hwrite.seq htail
      · simpa [bitWords, υ, List.append_assoc] using hout

end LiteralBitEmitterRAM
end FairDivision.FE.Hardness
