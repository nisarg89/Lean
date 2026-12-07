import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryInputCodec
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeUnaryRAM
import Mathlib.Tactic

/-!
# Safe fixed unary field reader for public StrongSperner words

The public source codec charges numerical side lengths in unary. The
existing FE guarded unary reader handles malformed and exhausted input.
This wrapper stores each decoded field in a persistent source register.
It is a physical reader, not an invocation of the Lean list parser.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryFieldRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM CircuitSafeUnaryRAM
open StrongSpernerUnaryInputCodec

/-- The unary public codec has exactly this natural-number tape. -/
theorem bitWords_unaryNatBits (k : ℕ) :
    bitWords (unaryNatBits k) =
      List.replicate k 1 ++ [0] := by
  simp [bitWords, unaryNatBits, bitWord,
    List.map_append]

/-- A single fixed guarded scan, followed by a register copy. -/
def readAndSaveUnary (target : String) : Com :=
  .seq readSafeUnaryHeader
    (.assign target (.var "graph.header.len"))

/-- Exact physical parsing of one canonical unary field. The reader's
existing all-word theorem supplies total malformed-input behavior. -/
theorem readAndSaveUnary_spec
    (target : String) (B k : ℕ) (tail : List ℕ)
    (hB : 1 < B)
    (hcount : k + 1 < B)
    (hlength :
      (List.replicate k 1 ++ 0 :: tail).length < B)
    (hremaining : target ≠ "input.remaining")
    (hvalid : target ≠ "input.valid") :
    Spec B
      (fun σ =>
        σ.inp = bitWords (unaryNatBits k) ++ tail ∧
        σ.vars "input.remaining" =
          (bitWords (unaryNatBits k) ++ tail).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (readAndSaveUnary target)
      (fun σ τ =>
        τ.vars target = k ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (100 * (k + 1) + 16) := by
  intro σ ⟨hin, hrem, hval, hbounded⟩
  have hinput : σ.inp =
      List.replicate k 1 ++ 0 :: tail := by
    simpa [bitWords_unaryNatBits, List.append_assoc]
      using hin
  have hrem' : σ.vars "input.remaining" =
      (List.replicate k 1 ++ 0 :: tail).length := by
    simpa [bitWords_unaryNatBits, List.append_assoc]
      using hrem
  obtain ⟨υ, hrRead, hlen, _, hinυ,
    hremυ, hvalυ, hboundedυ, houtυ⟩ :=
    (readSafeUnaryHeader_spec B k tail
      hB hcount hlength) σ
      ⟨hinput, hrem', hval, hbounded⟩
  have hkB : k < B := by omega
  have eread : (Expr.var "graph.header.len").evalB B υ =
      some k := by
    simpa [hlen] using
      (evalB_var (B := B) (σ := υ)
        (x := "graph.header.len")
        (by simpa [hlen] using hkB))
  let τ := υ.setVar target k
  have hrSave : Run B
      (.assign target (.var "graph.header.len")) υ τ 2 := by
    simpa [τ, Expr.size] using Run.assign eread
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [readAndSaveUnary, Nat.add_assoc] using
      hrRead.seq hrSave
  · simp [τ]
  · simpa [τ] using hinυ
  · simpa [τ, Ne.symm hremaining] using hremυ
  · simpa [τ, Ne.symm hvalid] using hvalυ
  · exact hrSave.inpBounded hboundedυ
  · simpa [τ] using houtυ

end StrongSpernerUnaryFieldRAM
end FairDivision.FE.Hardness
