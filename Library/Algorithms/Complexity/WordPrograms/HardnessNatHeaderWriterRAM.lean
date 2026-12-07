import Algorithms.Complexity.WordPrograms.HardnessNatHeaderUnaryRAM
import Lax109476Proofs.RamBitLength

/-!
# Exact costed FE dimension-field writer

The program counts the dimension's bits, writes that many unary one-bits and
a zero marker, then writes the low-order-first binary digits. It emits the
public `lengthPrefixedNatBits` field, represented as zero/one natural output
words.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace NatHeaderWriterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

/-- One uniform program for a self-delimiting natural-number field. -/
def emitNatHeader : Com :=
  .seq (.assign "bits.v" (.var "hdr.v"))
    (.seq Lax109476Proofs.RamBitLength.bitLength
      (.seq (.assign "hdr.k" (.var "bits.k"))
        (.seq NatHeaderUnaryRAM.emitUnaryPrefix
          NatHeaderBinaryLoopRAM.emitBinaryBits)))

/-- The output tape is exactly the public FE dimension code. -/
theorem emitNatHeader_spec (B n : ℕ)
    (hB : 2 < B) (hnB : n < B) :
    Spec B (fun σ => σ.vars "hdr.v" = n)
      emitNatHeader
      (fun σ τ =>
        τ.out = σ.out ++
          bitWords (FairDivision.FE.lengthPrefixedNatBits n))
      (40 * n.size + 22) := by
  intro σ hσn
  have hσnB : σ.vars "hdr.v" < B := by
    simpa [hσn] using hnB
  have hread : (Expr.var "hdr.v").evalB B σ = some n := by
    simpa only [hσn] using
      (evalB_var (B := B) (σ := σ) (x := "hdr.v") hσnB)
  let υ := σ.setVar "bits.v" n
  have hrRead : Run B (.assign "bits.v" (.var "hdr.v"))
      σ υ 2 := by
    simpa [υ, Expr.size] using (Run.assign hread)
  have hsizeB : n.size < B := by
    have hsize : n.size ≤ n :=
      Nat.size_le.2 n.lt_two_pow_self
    omega
  obtain ⟨θ, hrSize, hθv, hθk⟩ :=
    Lax109476Proofs.RamBitLength.bitLength_spec B n hB hnB
      υ (by simp [υ])
  have hθhdr : θ.vars "hdr.v" = n := by
    rw [hrSize.frame_var "hdr.v" (by decide)]
    simpa [υ] using hσn
  have hθout : θ.out = σ.out := by
    rw [hrSize.out_eq (by decide)]
    rfl
  have hθkB : θ.vars "bits.k" < B := by
    simpa [hθk] using hsizeB
  have hkEval : (Expr.var "bits.k").evalB B θ =
      some n.size := by
    simpa only [hθk] using
      (evalB_var (B := B) (σ := θ) (x := "bits.k") hθkB)
  let κ := θ.setVar "hdr.k" n.size
  have hrCount : Run B (.assign "hdr.k" (.var "bits.k"))
      θ κ 2 := by
    simpa [κ, Expr.size] using (Run.assign hkEval)
  have hκhdr : κ.vars "hdr.v" = n := by
    simpa [κ] using hθhdr
  obtain ⟨θUnary, hrUnary, hUnaryOut, hUnaryCount⟩ :=
    NatHeaderUnaryRAM.emitUnaryPrefix_spec B n.size
      (by omega) hsizeB κ (by simp [κ])
  have hUnaryValue : θUnary.vars "hdr.v" = n := by
    rw [hrUnary.frame_var "hdr.v" (by decide)]
    exact hκhdr
  obtain ⟨τ, hrBinary, hout, hzero⟩ :=
    NatHeaderBinaryLoopRAM.emitBinaryBits_spec B n
      hB hnB θUnary hUnaryValue
  refine ⟨τ, ?_, ?_⟩
  · simpa [emitNatHeader] using
      (hrRead.seq (hrSize.seq
        (hrCount.seq (hrUnary.seq hrBinary)))).mono (by omega)
  · calc
      τ.out = θUnary.out ++ bitWords n.bits := hout
      _ = κ.out ++ List.replicate n.size 1 ++ [0] ++
          bitWords n.bits := by rw [hUnaryOut]
      _ = σ.out ++ bitWords
          (FairDivision.FE.lengthPrefixedNatBits n) := by
            simp [κ, hθout, bitWords, bitWord,
              lengthPrefixedNatBits_eq_bits,
              List.map_append, List.append_assoc]

end NatHeaderWriterRAM
end FairDivision.FE.Hardness
