import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawOutputRepresentationCore
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateTableRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryFieldRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import Mathlib.Tactic

/-!
# Physical output-address column of a StrongSperner circuit

After the Boolean gate table, the public source contains one unary
gate address for each of the N circuit outputs. The fixed command
below reads one address and stores it in the final raw column. Source
only; uncompiled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawOutputRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerUnaryFieldRAM
open MarketTagArrayPrefix

/-- One fixed unary parse and one array store. -/
def readAndStoreRawOutput : Com :=
  .seq (readAndSaveUnary "source.output.val")
    (.store "raw.output" (.var "source.output.i")
      (.var "source.output.val"))

theorem readAndStoreRawOutput_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin N) (tail : List ℕ)
    (hB : 1 < B)
    (hN : N < B)
    (hgates : gates < B)
    (hwordB :
      (bitWords (unaryFinBits (C.circuit.output i)) ++
        tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "source.output.i" = i.val ∧
        RawOutputPrefix C i.val σ ∧
        σ.inp =
          bitWords (unaryFinBits (C.circuit.output i)) ++
          tail ∧
        σ.vars "input.remaining" = σ.inp.length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readAndStoreRawOutput
      (fun σ τ =>
        τ.vars "source.output.i" = i.val ∧
        RawOutputPrefix C (i.val + 1) τ ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (100 * ((C.circuit.output i).val + 1) + 19) := by
  intro σ ⟨hindex, hprefix, hin, hremaining,
    hvalid, hbounded⟩
  let v := (C.circuit.output i).val
  have hvCount : v + 1 < B := by
    have hv : v < gates := (C.circuit.output i).isLt
    omega
  have hlength :
      (List.replicate v 1 ++ 0 :: tail).length < B := by
    simpa [unaryFinBits, bitWords_unaryNatBits,
      List.append_assoc, v] using hwordB
  obtain ⟨υ, hrRead, hvalueυ, hinυ,
    hremainingυ, hvalidυ, hboundedυ, houtυ⟩ :=
    (readAndSaveUnary_spec
      "source.output.val" B v tail hB hvCount
      hlength (by decide) (by decide)) σ
      ⟨by simpa [unaryFinBits, v] using hin,
        by simpa [hin, unaryFinBits, v] using hremaining,
        hvalid, hbounded⟩
  have hindexυ : υ.vars "source.output.i" = i.val := by
    rw [hrRead.frame_var "source.output.i" (by decide)]
    exact hindex
  have hprefixυ : RawOutputPrefix C i.val υ := by
    have harr : υ.arrs "raw.output" =
        σ.arrs "raw.output" :=
      hrRead.frame_arr "raw.output" (by decide)
    simpa [RawOutputPrefix, harr] using hprefix
  have hidxB : i.val < B := i.isLt.trans hN
  have hidxEval :
      (Expr.var "source.output.i").evalB B υ =
        some i.val := by
    simpa only [hindexυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "source.output.i")
        (by simpa only [hindexυ] using hidxB))
  have hvB : v < B := by omega
  have hvalueEval :
      (Expr.var "source.output.val").evalB B υ =
        some v := by
    simpa only [hvalueυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "source.output.val")
        (by simpa only [hvalueυ] using hvB))
  have hvlen : i.val < (outputAddressWords C).length := by simpa only [outputAddressWords_length] using i.isLt
  have hcell : (outputAddressWords C)[i.val] = v := by
    simp [outputAddressWords, v]
  have hcapacity : i.val <
      (υ.arrs "raw.output").length := by
    rw [hprefixυ.1, outputAddressWords_length]
    exact i.isLt
  let τ := υ.setArr "raw.output" i.val v
  have hrStore : Run B
      (.store "raw.output" (.var "source.output.i")
        (.var "source.output.val")) υ τ 3 := by
    simpa [τ, Expr.size] using
      Run.store hidxEval hvalueEval hcapacity
  have hprefixτ : RawOutputPrefix C (i.val + 1) τ := by
    simpa [RawOutputPrefix, τ, Env.setArr, hcell] using
      (PrefixFilled.step (outputAddressWords C)
        (υ.arrs "raw.output") i.val hprefixυ
        (by simpa [outputAddressWords_length]
          using i.isLt))
  refine ⟨τ, ?_, ?_, hprefixτ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [readAndStoreRawOutput] using
      hrRead.seq hrStore
  · simpa [τ] using hindexυ
  · simpa [τ] using hinυ
  · simpa [τ] using hremainingυ
  · simpa [τ] using hvalidυ
  · exact hrStore.inpBounded hboundedυ
  · exact (hrStore.out_eq (by decide)).trans houtυ

end StrongSpernerRawOutputRAM
end FairDivision.FE.Hardness
