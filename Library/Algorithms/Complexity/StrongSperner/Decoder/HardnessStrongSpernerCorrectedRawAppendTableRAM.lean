import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedRawAppendGateRAM
import Mathlib.Tactic

/-!
# Full physical original StrongSperner gate append

This counted loop traverses the parsed public gate table in order.
The corrected unary label bank ends at its four-gate-per-coordinate
boundary region.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedRawAppendTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerCorrectedRawAppendGateRAM
open StrongSpernerCorrectedRawAppendFields
open StrongSpernerDecoderOutputMapNumeric
open StrongSpernerRawDescriptorFinish
open StrongSpernerLabelBoolGateStoreRAM
open StrongSpernerRawGateArraysRAM

private def rawBase (N M : ℕ) : ℕ :=
  N * unaryDecoderGates M

def correctedRawAppendBody : Com :=
  .seq emitCorrectedRawAppendGate
    (.assign "unary.original.i"
      (.add (.var "unary.original.i")
        (.lit 1)))

def emitCorrectedRawAppendTable : Com :=
  .seq (.assign "unary.original.i" (.lit 0))
    (.while (.lt (.var "unary.original.i") (.var "unary.original.count")) correctedRawAppendBody)

private def AppendInvariant
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let P := C.unaryCorrectedLabelCircuit hM
  ρ.vars "unary.original.i" ≤ gates ∧
    ρ.vars "unary.original.count" = gates ∧
    ρ.vars "unary.rawBase" = rawBase N M ∧
    ρ.vars "parallel.inputOffset" = 0 ∧
    ρ.vars "parallel.gateOffset" =
      rawBase N M ∧
    RawSourceDescriptorArrays C ρ ∧
    ρ.arrs "unary.decoderOutput" =
      decoderOutputWords N M ∧
    LabelBoolGatePrefixes P
      (rawBase N M +
        ρ.vars "unary.original.i") ρ ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitCorrectedRawAppendTable_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (hB : 9 < B)
    (hBinaryInputs : N * Nat.size M < B)
    (hUnaryInputs : N * M < B)
    (hOriginalGates : gates < B)
    (hRawBase : rawBase N M < B)
    (hCorrected :
      rawBase N M + gates + N * 4 < B)
    (hOperandBounds : ∀ i : Fin gates,
      boolFirstOperand (C.circuit.gate i) +
        rawBase N M < B ∧
      boolSecondOperand (C.circuit.gate i) +
        rawBase N M < B) :
    let P := C.unaryCorrectedLabelCircuit hM
    Spec B
      (fun σ =>
        σ.vars "unary.original.count" = gates ∧
        σ.vars "unary.rawBase" = rawBase N M ∧
        σ.vars "parallel.inputOffset" = 0 ∧
        σ.vars "parallel.gateOffset" =
          rawBase N M ∧
        RawSourceDescriptorArrays C σ ∧
        σ.arrs "unary.decoderOutput" =
          decoderOutputWords N M ∧
        LabelBoolGatePrefixes P
          (rawBase N M) σ)
      emitCorrectedRawAppendTable
      (fun σ τ =>
        RawSourceDescriptorArrays C τ ∧
        τ.arrs "unary.decoderOutput" =
          decoderOutputWords N M ∧
        LabelBoolGatePrefixes P
          (rawBase N M + gates) τ ∧
        τ.vars "unary.original.i" = gates ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((58 + 4) * gates + 6) := by
  dsimp
  intro σ ⟨hCountσ, hBaseσ,
    hInputOffsetσ, hGateOffsetσ,
    hRawσ, hMapσ,
    hPrefixσ⟩
  let P := C.unaryCorrectedLabelCircuit hM
  let I := AppendInvariant C hM σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "unary.original.i" < gates)
      correctedRawAppendBody
      (fun ρ θ => I θ ∧
        θ.vars "unary.original.i" =
          ρ.vars "unary.original.i" + 1)
      58 := by
    intro ρ ⟨⟨hIndexLe, hCountρ,
      hBaseρ, hInputOffsetρ,
      hGateOffsetρ, hRawρ,
      hMapρ, hPrefixρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "unary.original.i"
    let i : Fin gates := ⟨k, hlt⟩
    have hAddress :
        (unaryCorrectedOldGate (N := N) (FairDivision.FE.BoolCircuit.composeRightGate
          (ga := N * unaryDecoderGates M) i)).val = rawBase N M + k :=
      correctedOriginalGate_address i
    obtain ⟨hArg0Sum, hArg1Sum⟩ :=
      hOperandBounds i
    obtain ⟨υ, rGate, hRawυ,
      hMapυ, hPrefixυ,
      hIndexυ, hinυ, houtυ⟩ :=
      (emitCorrectedRawAppendGate_spec
        C hM i hB hBinaryInputs
        hUnaryInputs hOriginalGates
        hRawBase hCorrected
        hArg0Sum hArg1Sum)
        ρ ⟨hRawρ, hMapρ, rfl,
          hBaseρ, hInputOffsetρ,
          hGateOffsetρ,
          by simpa only [hAddress] using hPrefixρ⟩
    have hIndexValue : υ.vars "unary.original.i" = k := hIndexυ
    have eIndex :
        (Expr.var "unary.original.i").evalB B υ = some k := by
      simpa only [hIndexValue] using
        (evalB_var (B := B) (σ := υ)
          (x := "unary.original.i")
          (by simpa only [hIndexValue] using
            hlt.trans hOriginalGates))
    have eNext :
        (Expr.add (.var "unary.original.i")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eIndex
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hIndexValue,
            Bop.apply_add] using
            (by omega : k + 1 < B)))
    let θ := υ.setVar "unary.original.i"
      (k + 1)
    have rIncrement : Run B
        (.assign "unary.original.i"
          (.add (.var "unary.original.i")
            (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBody := rGate.seq rIncrement
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [rBody.frame_var
          "unary.original.count" (by decide)]
        exact hCountρ
      · rw [rBody.frame_var "unary.rawBase"
          (by decide)]
        exact hBaseρ
      · rw [rBody.frame_var
          "parallel.inputOffset" (by decide)]
        exact hInputOffsetρ
      · rw [rBody.frame_var
          "parallel.gateOffset" (by decide)]
        exact hGateOffsetρ
      · simpa [θ,
          RawSourceDescriptorArrays]
          using hRawυ
      · simpa [θ] using hMapυ
      · simpa [θ, hAddress, Nat.add_assoc,
          LabelBoolGatePrefixes]
          using hPrefixυ
      · simpa [θ, hinυ] using hinρ
      · simpa [θ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [correctedRawAppendBody]
        using rBody,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "unary.original.i" ≤ gates :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "unary.original.count" = gates :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "unary.original.i" "unary.original.count"
    I gates 58 hOriginalGates
    hle hcount hstep
  have hpre : I
      (σ.setVar "unary.original.i" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hCountσ
    · simpa [Env.setVar] using hBaseσ
    · simpa [Env.setVar] using hInputOffsetσ
    · simpa [Env.setVar] using hGateOffsetσ
    · simpa [Env.setVar,
        RawSourceDescriptorArrays]
        using hRawσ
    · simpa [Env.setVar] using hMapσ
    · simpa [Env.setVar,
        LabelBoolGatePrefixes]
        using hPrefixσ
  obtain ⟨τ, hr, hIτ, hIndexτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, _, _, _, hRawτ,
      hMapτ, hPrefixτ,
      hinτ, houtτ⟩
  exact ⟨τ,
    by simpa [emitCorrectedRawAppendTable]
      using hr,
    hRawτ, hMapτ,
    by simpa [hIndexτ]
      using hPrefixτ,
    hIndexτ, hinτ, houtτ⟩

end StrongSpernerCorrectedRawAppendTableRAM
end FairDivision.FE.Hardness
