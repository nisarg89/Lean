import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawOutputWordPrefix
import Lax808846Proofs.Reasoning

/-!
# Fixed physical scan of all public StrongSperner output addresses

This is the second descriptor producer for the public source circuit:
one fixed RAM loop fills the N output-address cells.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawOutputTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerRawOutputRAM
open StrongSpernerRawOutputWordPrefix

def RawOutputTableInvariant {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (tail O : List ℕ) (ρ : Env) : Prop :=
  ρ.vars "source.output.i" ≤ N ∧
  ρ.vars "source.output.count" = N ∧
  RawOutputPrefix C (ρ.vars "source.output.i") ρ ∧
  ρ.inp = unreadRawOutputWords C
    (ρ.vars "source.output.i") ++ tail ∧
  ρ.vars "input.remaining" = ρ.inp.length ∧
  ρ.vars "input.valid" = 1 ∧
  ρ.InpBounded B ∧
  ρ.inp.length < B ∧
  ρ.out = O

def rawOutputTableBody : Com :=
  .seq readAndStoreRawOutput
    (.assign "source.output.i"
      (.add (.var "source.output.i") (.lit 1)))

def readAllRawOutputs : Com :=
  .seq (.assign "source.output.i" (.lit 0))
    (.while (.lt (.var "source.output.i")
      (.var "source.output.count"))
      rawOutputTableBody)

theorem readAllRawOutputs_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (tail : List ℕ)
    (hB : 1 < B)
    (hN : N < B)
    (hgates : gates < B)
    (hwordB :
      (bitWords (boolOutputBits N gates
        C.circuit.output) ++ tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "source.output.count" = N ∧
        RawOutputPrefix C 0 σ ∧
        σ.inp = bitWords (boolOutputBits N gates
          C.circuit.output) ++ tail ∧
        σ.vars "input.remaining" = σ.inp.length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readAllRawOutputs
      (fun σ τ =>
        τ.vars "source.output.i" = N ∧
        RawOutputPrefix C N τ ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      ((100 * (gates + 1) + 23) * N + 6) := by
  intro σ ⟨hcountσ, hprefixσ, hinσ,
    hremainingσ, hvalidσ, hboundedσ⟩
  let I := RawOutputTableInvariant (B := B)
    C tail σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "source.output.i" < N)
      rawOutputTableBody
      (fun ρ θ => I θ ∧
        θ.vars "source.output.i" =
          ρ.vars "source.output.i" + 1)
      (100 * (gates + 1) + 19) := by
    intro ρ ⟨⟨hle, hcount, hprefix,
      hin, hremaining, hvalid, hbounded,
      hlength, hout⟩, hlt⟩
    let k := ρ.vars "source.output.i"
    let i : Fin N := ⟨k, hlt⟩
    have hrecord : ρ.inp =
        bitWords (unaryFinBits
          (C.circuit.output i)) ++
        (unreadRawOutputWords C (k + 1) ++ tail) := by
      rw [hin, unreadRawOutputWords_step C k hlt, List.append_assoc]
    have hrecordLength :
        (bitWords (unaryFinBits
          (C.circuit.output i)) ++
        (unreadRawOutputWords C (k + 1) ++ tail)).length
          < B := by
      simpa [hrecord] using hlength
    obtain ⟨υ, hrRecord, hkυ, hprefixυ,
      hinυ, hremainingυ, hvalidυ,
      hboundedυ, houtυ⟩ :=
      (readAndStoreRawOutput_spec C i
        (unreadRawOutputWords C (k + 1) ++ tail)
        hB hN hgates hrecordLength) ρ
        ⟨rfl, hprefix, hrecord,
          by simpa [hrecord] using hremaining,
          hvalid, hbounded⟩
    have hkB : k < B := hlt.trans hN
    have hkNextB : k + 1 < B := by omega
    have hidx : (Expr.var "source.output.i").evalB B υ =
        some k := by
      simpa only [hkυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "source.output.i")
          (by simpa only [hkυ] using hkB))
    have hone : (Expr.lit 1).evalB B υ = some 1 :=
      evalB_lit (by omega)
    have hnext :
        (Expr.add (.var "source.output.i") (.lit 1)).evalB B υ
          = some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) hidx hone
          (by simpa only [hkυ, Bop.apply_add]
            using hkNextB))
    let θ := υ.setVar "source.output.i" (k + 1)
    have hrInc : Run B
        (.assign "source.output.i"
          (.add (.var "source.output.i") (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using Run.assign hnext
    have hcountθ :
        θ.vars "source.output.count" = N := by
      rw [show θ.vars "source.output.count" =
        υ.vars "source.output.count" by simp [θ, Env.setVar],
        hrRecord.frame_var "source.output.count"
          (by decide)]
      exact hcount
    have htailLe :
        (unreadRawOutputWords C (k + 1) ++ tail).length
          ≤ ρ.inp.length := by
      rw [hrecord]
      simp
    have hlengthθ : θ.inp.length < B := by
      simpa [θ, hinυ] using
        lt_of_le_of_lt htailLe hlength
    have hIθ : I θ := by
      refine ⟨by simp [θ, Env.setVar]; omega,
        hcountθ, ?_, ?_, ?_, ?_, ?_,
        hlengthθ, ?_⟩
      · simpa [θ, i, RawOutputPrefix, Env.setVar] using hprefixυ
      · simpa [θ, Env.setVar] using hinυ
      · simpa [θ, Env.setVar, hinυ] using hremainingυ
      · simpa [θ, Env.setVar] using hvalidυ
      · exact hrInc.inpBounded hboundedυ
      · simpa [θ, Env.setVar, houtυ] using hout
    have hvalueBound :
        (C.circuit.output i).val + 1 ≤ gates :=
      Nat.succ_le_of_lt (C.circuit.output i).isLt
    refine ⟨θ, ?_, hIθ, ?_⟩
    · have hr := hrRecord.seq hrInc
      simpa [rawOutputTableBody] using
        hr.mono (by omega)
    · simp [θ, Env.setVar, k]
  have hle : ∀ ρ, I ρ →
      ρ.vars "source.output.i" ≤ N := fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "source.output.count" = N :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "source.output.i" "source.output.count"
      I N (100 * (gates + 1) + 19)
      hN hle hcount hstep
  have hpre : I (σ.setVar "source.output.i" 0) := by
    refine ⟨by simp [Env.setVar],
      by simpa [Env.setVar] using hcountσ,
      by simpa [RawOutputPrefix, Env.setVar] using hprefixσ,
      ?_, ?_, ?_, ?_, ?_, by simp [Env.setVar]⟩
    · simpa [Env.setVar, unreadRawOutputWords_zero]
        using hinσ
    · simpa [Env.setVar] using hremainingσ
    · simpa [Env.setVar] using hvalidσ
    · simpa [Env.InpBounded, Env.setVar] using hboundedσ
    · simpa [Env.setVar, hinσ] using hwordB
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ := hloop σ hpre
  rcases hIτ with
    ⟨_, _, hprefixτ, hinτ, hremainingτ,
      hvalidτ, hboundedτ, _, houtτ⟩
  refine ⟨τ, ?_, hcursorτ, ?_, ?_, ?_,
    hvalidτ, hboundedτ, houtτ⟩
  · simpa [readAllRawOutputs] using hr
  · simpa [hcursorτ] using hprefixτ
  · simpa [hcursorτ, unreadRawOutputWords_finish]
      using hinτ
  · simpa [show τ.inp = tail by
      simpa [hcursorτ, unreadRawOutputWords_finish]
        using hinτ] using hremainingτ

end StrongSpernerRawOutputTableRAM
end FairDivision.FE.Hardness
