import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedDecoderCopyRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# One coordinate block of the corrected unary decoder prefix

The fixed inner loop reads every gate of the standalone decoder and
writes the corresponding coordinate block of the final corrected
label bank.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedDecoderBlockRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerCorrectedDecoderCopyRAM
open StrongSpernerCorrectedDecoderPrefixFields
open StrongSpernerDecoderBoolGateStoreRAM
open StrongSpernerLabelBoolGateStoreRAM
open StrongSpernerParallelNumericGateArrays
open StrongSpernerRawGateArraysRAM

def correctedDecoderBlockBody : Com :=
  .seq copyOneCorrectedDecoderGate
    (.assign "parallel.gate.i"
      (.add (.var "parallel.gate.i")
        (.lit 1)))

def copyCorrectedDecoderBlock : Com :=
  .seq (.assign "parallel.gate.i" (.lit 0))
    (.while (.lt (.var "parallel.gate.i") (.var "label.gate.count")) correctedDecoderBlockBody)

private def BlockInvariant
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (copy : Fin N)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let Q := unaryDecoderCircuit M hM
  let P := C.unaryCorrectedLabelCircuit hM
  DecoderBoolGateArrays Q ρ ∧
    ρ.vars "parallel.copy" = copy.val ∧
    ρ.vars "parallel.gate.i" ≤
      unaryDecoderGates M ∧
    ρ.vars "label.input.count" = M ∧
    ρ.vars "label.gate.count" =
      unaryDecoderGates M ∧
    LabelBoolGatePrefixes P
      (unaryDecoderGates M * copy.val +
        ρ.vars "parallel.gate.i") ρ ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem copyCorrectedDecoderBlock_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (copy : Fin N)
    (hB : 9 < B)
    (hMInput : M < B)
    (hDecoder : unaryDecoderGates M < B)
    (hNInput : N * M < B)
    (hNDecoder : N * unaryDecoderGates M < B)
    (hCorrected :
      N * unaryDecoderGates M + gates + N * 4 < B)
    (hCopyB : copy.val < B)
    (hShift : ∀ i : Fin (unaryDecoderGates M),
      M * copy.val < B ∧
      unaryDecoderGates M * copy.val < B ∧
      boolFirstOperand
        ((unaryDecoderCircuit M hM).gate i) +
        M * copy.val < B ∧
      boolFirstOperand
        ((unaryDecoderCircuit M hM).gate i) +
        unaryDecoderGates M * copy.val < B ∧
      boolSecondOperand
        ((unaryDecoderCircuit M hM).gate i) +
        unaryDecoderGates M * copy.val < B) :
    let Q := unaryDecoderCircuit M hM
    let P := C.unaryCorrectedLabelCircuit hM
    Spec B
      (fun σ =>
        DecoderBoolGateArrays Q σ ∧
        σ.vars "parallel.copy" = copy.val ∧
        σ.vars "label.input.count" = M ∧
        σ.vars "label.gate.count" =
          unaryDecoderGates M ∧
        LabelBoolGatePrefixes P
          (unaryDecoderGates M * copy.val) σ)
      copyCorrectedDecoderBlock
      (fun σ τ =>
        DecoderBoolGateArrays Q τ ∧
        LabelBoolGatePrefixes P
          (unaryDecoderGates M *
            (copy.val + 1)) τ ∧
        τ.vars "parallel.copy" = copy.val ∧
        τ.vars "parallel.gate.i" =
          unaryDecoderGates M ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((50 + 4 + 4) *
        unaryDecoderGates M + 6) := by
  dsimp
  intro σ ⟨hDecoderσ, hCopyσ,
    hInputCountσ, hGateCountσ,
    hPrefixσ⟩
  let Q := unaryDecoderCircuit M hM
  let P := C.unaryCorrectedLabelCircuit hM
  let I := BlockInvariant C hM copy
    σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "parallel.gate.i" <
          unaryDecoderGates M)
      correctedDecoderBlockBody
      (fun ρ θ => I θ ∧
        θ.vars "parallel.gate.i" =
          ρ.vars "parallel.gate.i" + 1)
      (50 + 4) := by
    intro ρ ⟨⟨hDecoderρ, hCopyρ,
      hIndexLeρ, hInputCountρ,
      hGateCountρ, hPrefixρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "parallel.gate.i"
    let i : Fin (unaryDecoderGates M) :=
      ⟨k, hlt⟩
    let address0 : Fin
      (N * unaryDecoderGates M) :=
      finProdFinEquiv (copy, i)
    let address := unaryCorrectedOldGate (N := N)
      (FairDivision.FE.BoolCircuit.composeLeftGate
        (gb := gates) address0)
    have hAddress : address.val =
        unaryDecoderGates M * copy.val + k := by
      calc
        address.val = address0.val :=
          correctedParallelDecoder_address
            (N := N) (M := M) (gates := gates) address0
        _ = i.val + unaryDecoderGates M * copy.val :=
          finProdFinEquiv_numeric copy i
        _ = unaryDecoderGates M * copy.val + k := by
          change k + unaryDecoderGates M * copy.val =
            unaryDecoderGates M * copy.val + k
          exact Nat.add_comm _ _
    obtain ⟨υ, rGate, hDecoderυ,
      hPrefixυ, hCopyυ, hiυ,
      hinυ, houtυ⟩ :=
      (copyOneCorrectedDecoderGate_spec
        C hM copy i hB hMInput
        hDecoder hNInput hNDecoder
        hCorrected
        (hShift i).1 (hShift i).2.1
        (hShift i).2.2.1
        (hShift i).2.2.2.1
        (hShift i).2.2.2.2)
        ρ ⟨hDecoderρ, hCopyρ, rfl,
          hInputCountρ, hGateCountρ,
          by
            change LabelBoolGatePrefixes P address.val ρ
            rw [hAddress]
            exact hPrefixρ⟩
    change υ.vars "parallel.gate.i" = k at hiυ
    have hNextB : k + 1 < B := by
      omega
    have eIndex :
        (Expr.var "parallel.gate.i").evalB B υ =
          some k := by
      simpa [hiυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "parallel.gate.i")
          (by simpa [hiυ] using
            hlt.trans hDecoder))
    have eNext :
        (Expr.add (.var "parallel.gate.i")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eIndex
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hiυ,
            Bop.apply_add] using hNextB))
    let θ := υ.setVar "parallel.gate.i"
      (k + 1)
    have rIncrement : Run B
        (.assign "parallel.gate.i"
          (.add (.var "parallel.gate.i")
            (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBody := rGate.seq rIncrement
    have hIθ : I θ := by
      refine ⟨by simpa [θ,
          DecoderBoolGateArrays] using hDecoderυ,
        ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · simpa [θ] using hCopyυ
      · simp [θ]
        omega
      · rw [rBody.frame_var
          "label.input.count" (by decide)]
        exact hInputCountρ
      · rw [rBody.frame_var
          "label.gate.count" (by decide)]
        exact hGateCountρ
      · have hPrefixStep : LabelBoolGatePrefixes P
            (address.val + 1) υ := hPrefixυ
        rw [hAddress] at hPrefixStep
        change LabelBoolGatePrefixes P
          (unaryDecoderGates M * copy.val + (k + 1)) θ
        simpa [θ, LabelBoolGatePrefixes,
          Nat.add_assoc] using hPrefixStep
      · simpa [θ, hinυ] using hinρ
      · simpa [θ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [correctedDecoderBlockBody]
        using rBody,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "parallel.gate.i" ≤
        unaryDecoderGates M :=
    fun _ h => h.2.2.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "label.gate.count" =
        unaryDecoderGates M :=
    fun _ h => h.2.2.2.2.1
  have hloop := Spec.forRangeZero
    "parallel.gate.i" "label.gate.count"
    I (unaryDecoderGates M) (50 + 4)
    hDecoder hle hcount hstep
  have hpre : I
      (σ.setVar "parallel.gate.i" 0) := by
    refine ⟨?_, ?_, by simp [Env.setVar],
      ?_, ?_, ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [DecoderBoolGateArrays]
        using hDecoderσ
    · simpa [Env.setVar] using hCopyσ
    · simpa [Env.setVar] using hInputCountσ
    · simpa [Env.setVar] using hGateCountσ
    · simpa [Env.setVar,
        LabelBoolGatePrefixes]
        using hPrefixσ
  obtain ⟨τ, hr, hIτ, hIndexτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨hDecoderτ, hCopyτ, _, _, _,
      hPrefixτ, hinτ, houtτ⟩
  exact ⟨τ,
    by simpa [copyCorrectedDecoderBlock]
      using hr,
    hDecoderτ,
    by simpa [hIndexτ, Nat.mul_succ,
      Nat.add_comm] using hPrefixτ,
    hCopyτ, hIndexτ,
    hinτ, houtτ⟩

end StrongSpernerCorrectedDecoderBlockRAM
end FairDivision.FE.Hardness
