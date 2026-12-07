import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryFieldRAM
import Mathlib.Tactic

/-!
# Three public unary StrongSperner dimensions

The source word begins with unary N, M, and original Boolean gate count.
Three calls to the same fixed guarded reader store them in persistent
registers. The input suffix remains the Boolean gate/output table.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryTripleRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM StrongSpernerUnaryInputCodec
open StrongSpernerUnaryFieldRAM

/-- One fixed command independent of the three decoded values. -/
def readThreeUnaryDimensions : Com :=
  .seq (readAndSaveUnary "source.N")
    (.seq (readAndSaveUnary "source.M")
      (readAndSaveUnary "source.gates"))

/-- Exact canonical parsing, with a linear instruction count in the
three unary numerical dimensions. -/
theorem readThreeUnaryDimensions_spec
    (B N M gates : ℕ) (tail : List ℕ)
    (hB : 1 < B)
    (hN : N + 1 < B)
    (hM : M + 1 < B)
    (hG : gates + 1 < B)
    (hlength :
      (bitWords (unaryNatBits N) ++
        bitWords (unaryNatBits M) ++
        bitWords (unaryNatBits gates) ++ tail).length < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords (unaryNatBits N) ++
          bitWords (unaryNatBits M) ++
          bitWords (unaryNatBits gates) ++ tail ∧
        σ.vars "input.remaining" =
          (bitWords (unaryNatBits N) ++
            bitWords (unaryNatBits M) ++
            bitWords (unaryNatBits gates) ++ tail).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readThreeUnaryDimensions
      (fun σ τ =>
        τ.vars "source.N" = N ∧
        τ.vars "source.M" = M ∧
        τ.vars "source.gates" = gates ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      ((100 * (N + 1) + 16) +
        (100 * (M + 1) + 16) +
        (100 * (gates + 1) + 16)) := by
  intro σ ⟨hin, hremaining, hvalid, hbounded⟩
  let tailN := bitWords (unaryNatBits M) ++
    bitWords (unaryNatBits gates) ++ tail
  let tailM := bitWords (unaryNatBits gates) ++ tail
  have hlengthN :
      (List.replicate N 1 ++ 0 :: tailN).length < B := by
    simpa [tailN, bitWords_unaryNatBits,
      List.append_assoc] using hlength
  have hlengthM :
      (List.replicate M 1 ++ 0 :: tailM).length < B := by
    simp [tailM, bitWords_unaryNatBits] at hlength ⊢
    omega
  have hlengthG :
      (List.replicate gates 1 ++ 0 :: tail).length < B := by
    simp [bitWords_unaryNatBits] at hlength ⊢
    omega
  obtain ⟨υ, hrN, hnυ, hinυ, hremυ,
    hvalidυ, hboundedυ, houtυ⟩ :=
    (readAndSaveUnary_spec "source.N" B N tailN
      hB hN hlengthN (by decide) (by decide)) σ
      ⟨by simpa [tailN, List.append_assoc] using hin,
        by simpa [tailN, List.append_assoc] using hremaining,
        hvalid, hbounded⟩
  obtain ⟨θ, hrM, hmθ, hinθ, hremθ,
    hvalidθ, hboundedθ, houtθ⟩ :=
    (readAndSaveUnary_spec "source.M" B M tailM
      hB hM hlengthM (by decide) (by decide)) υ
      ⟨by simpa [tailN, tailM, List.append_assoc] using hinυ,
        by simpa [tailN, tailM, List.append_assoc] using hremυ,
        hvalidυ, hboundedυ⟩
  have hnθ : θ.vars "source.N" = N := by
    rw [hrM.frame_var "source.N" (by decide)]
    exact hnυ
  obtain ⟨τ, hrG, hgτ, hinτ, hremτ,
    hvalidτ, hboundedτ, houtτ⟩ :=
    (readAndSaveUnary_spec "source.gates" B gates tail
      hB hG hlengthG (by decide) (by decide)) θ
      ⟨by simpa [tailM] using hinθ,
        by simpa [tailM] using hremθ,
        hvalidθ, hboundedθ⟩
  have hnτ : τ.vars "source.N" = N := by
    rw [hrG.frame_var "source.N" (by decide)]
    exact hnθ
  have hmτ : τ.vars "source.M" = M := by
    rw [hrG.frame_var "source.M" (by decide)]
    exact hmθ
  refine ⟨τ, ?_, hnτ, hmτ, hgτ,
    hinτ, hremτ, hvalidτ,
    hboundedτ, ?_⟩
  · simpa [readThreeUnaryDimensions, Nat.add_assoc] using
      hrN.seq (hrM.seq hrG)
  · rw [houtτ, houtθ, houtυ]

end StrongSpernerUnaryTripleRAM
end FairDivision.FE.Hardness
