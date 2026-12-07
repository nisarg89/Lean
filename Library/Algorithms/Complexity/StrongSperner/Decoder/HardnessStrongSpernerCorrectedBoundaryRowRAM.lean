import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedBoundaryGateRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawDescriptorFinish
import Mathlib.Tactic

/-!
# Four physical boundary gates of one coordinate

The fixed four-iteration loop emits slots 0 through 3 in order and
advances the corrected-label prefix to the next coordinate. The
public raw gate/output bank is retained for subsequent coordinates.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedBoundaryRowRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerCorrectedBoundaryGateRAM
open StrongSpernerCorrectedBoundaryNumeric
open StrongSpernerRawDescriptorFinish
open StrongSpernerLabelBoolGateStoreRAM

def boundaryRowBody : Com :=
  .seq emitCorrectedBoundaryGate
    (.seq
      (.assign "raw.gate.i"
        (.add (.var "raw.gate.i") (.lit 1)))
      (.assign "unary.boundary.slot"
        (.add (.var "unary.boundary.slot")
          (.lit 1))))

def emitCorrectedBoundaryRow : Com :=
  .seq (.assign "unary.boundary.slot" (.lit 0))
    (.while (.lt (.var "unary.boundary.slot") (.var "unary.boundary.slot.limit")) boundaryRowBody)

def Prepared
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N) (ρ : Env) : Prop :=
  ρ.vars "unary.boundary.coordinate" =
    coordinate.val ∧
  ρ.vars "unary.boundary.exact0" =
    exactReference N M 0 coordinate.val ∧
  ρ.vars "unary.boundary.exact1" =
    exactReference N M 1 coordinate.val ∧
  ρ.vars "unary.boundary.exactM" =
    exactReference N M M coordinate.val ∧
  ρ.vars "unary.boundary.rawOutput" =
    (C.unaryRawRef hM coordinate).val ∧
  ρ.vars "unary.boundary.base0" =
    boundaryReference N M gates
      coordinate.val 0 ∧
  ρ.vars "unary.boundary.base1" =
    boundaryReference N M gates
      coordinate.val 1 ∧
  ρ.vars "unary.boundary.base2" =
    boundaryReference N M gates
      coordinate.val 2

private def RowInvariant
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let P := C.unaryCorrectedLabelCircuit hM
  ρ.vars "unary.boundary.slot" ≤ 4 ∧
    ρ.vars "unary.boundary.slot.limit" = 4 ∧
    ρ.vars "raw.gate.i" =
      boundaryReference N M gates
        coordinate.val 0 +
        ρ.vars "unary.boundary.slot" ∧
    LabelBoolGatePrefixes P
      (boundaryReference N M gates
        coordinate.val 0 +
        ρ.vars "unary.boundary.slot") ρ ∧
    Prepared C hM coordinate ρ ∧
    RawSourceDescriptorArrays C ρ ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitCorrectedBoundaryRow_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N)
    (hB : 9 < B)
    (hUnaryInputs : N * M < B)
    (hCorrected :
      N * unaryDecoderGates M + gates + N * 4 < B)
    (hExact0 : exactReference N M 0
      coordinate.val < B)
    (hExact1 : exactReference N M 1
      coordinate.val < B)
    (hExactM : exactReference N M M
      coordinate.val < B)
    (hRawOutput :
      (C.unaryRawRef hM coordinate).val < B)
    (hBase0 : boundaryReference
      N M gates coordinate.val 0 < B)
    (hBase1 : boundaryReference
      N M gates coordinate.val 1 < B)
    (hBase2 : boundaryReference
      N M gates coordinate.val 2 < B) :
    let P := C.unaryCorrectedLabelCircuit hM
    Spec B
      (fun σ =>
        σ.vars "unary.boundary.slot.limit" = 4 ∧
        σ.vars "raw.gate.i" =
          boundaryReference N M gates
            coordinate.val 0 ∧
        LabelBoolGatePrefixes P
          (boundaryReference N M gates
            coordinate.val 0) σ ∧
        Prepared C hM coordinate σ ∧
        RawSourceDescriptorArrays C σ)
      emitCorrectedBoundaryRow
      (fun σ τ =>
        LabelBoolGatePrefixes P
          (boundaryReference N M gates
            (coordinate.val + 1) 0) τ ∧
        τ.vars "raw.gate.i" =
          boundaryReference N M gates
            (coordinate.val + 1) 0 ∧
        τ.vars "unary.boundary.slot" = 4 ∧
        τ.vars "unary.boundary.coordinate" =
          coordinate.val ∧
        RawSourceDescriptorArrays C τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((47 + 4) * 4 + 6) := by
  dsimp
  intro σ ⟨hLimitσ, hCursorσ,
    hPrefixσ, hPreparedσ,
    hRawσ⟩
  let P := C.unaryCorrectedLabelCircuit hM
  let I := RowInvariant C hM coordinate
    σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "unary.boundary.slot" < 4)
      boundaryRowBody
      (fun ρ θ => I θ ∧
        θ.vars "unary.boundary.slot" =
          ρ.vars "unary.boundary.slot" + 1)
      47 := by
    intro ρ ⟨⟨hSlotLe, hLimitρ,
      hCursorρ, hPrefixρ,
      hPreparedρ, hRawρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "unary.boundary.slot"
    let slot : Fin 4 := ⟨k, hlt⟩
    let address := unaryCorrectedBlockGate
      (rawGates := C.unaryRawGates)
      coordinate slot
    have hAddress : (unaryCorrectedBlockGate
        (rawGates := C.unaryRawGates) coordinate slot).val =
        boundaryReference N M gates coordinate.val 0 + k :=
      boundaryReference_typed C coordinate slot
    have hNextAddress : (unaryCorrectedBlockGate
        (rawGates := C.unaryRawGates) coordinate slot).val + 1 =
        boundaryReference N M gates coordinate.val 0 + (k + 1) :=
      congrArg (fun i : ℕ => i + 1) hAddress
    rcases hPreparedρ with
      ⟨hCoordρ, he0ρ, he1ρ,
        heMρ, hRawOutputρ,
        hb0ρ, hb1ρ, hb2ρ⟩
    obtain ⟨υ, rGate, hPrefixυ,
      hCursorυ, hSlotυ,
      hinυ, houtυ⟩ :=
      (emitCorrectedBoundaryGate_spec
        C hM coordinate slot hB
        hUnaryInputs hCorrected
        hExact0 hExact1 hExactM
        hRawOutput hBase0 hBase1
        hBase2)
        ρ ⟨by simpa [hAddress]
            using hCursorρ,
          rfl, he0ρ, he1ρ,
          heMρ, hRawOutputρ,
          hb0ρ, hb1ρ, hb2ρ,
          by simpa [hAddress]
            using hPrefixρ⟩
    have hNextB :
        boundaryReference N M gates
          coordinate.val 0 + k + 1 < B := by
      have hcoord := coordinate.isLt
      simp [boundaryReference] at *
      omega
    have eCursor :
        (Expr.var "raw.gate.i").evalB B υ =
          some address.val := by
      have hCursor : υ.vars "raw.gate.i" = address.val := hCursorυ
      simpa only [hCursor] using
        (evalB_var (B := B) (σ := υ)
          (x := "raw.gate.i")
          (by simpa only [hCursor] using
            address.isLt.trans hCorrected))
    have eNextCursor :
        (Expr.add (.var "raw.gate.i")
          (.lit 1)).evalB B υ =
            some (address.val + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eCursor
          (evalB_lit (by omega : 1 < B))
          (by simpa only [address,
            Bop.apply_add, hAddress]
            using hNextB))
    let η := υ.setVar "raw.gate.i"
      (address.val + 1)
    have rCursor : Run B
        (.assign "raw.gate.i"
          (.add (.var "raw.gate.i")
            (.lit 1)))
        υ η 4 := by
      simpa [η, Expr.size] using
        Run.assign eNextCursor
    have eSlot :
        (Expr.var "unary.boundary.slot").evalB B η = some k := by
      have hs : η.vars "unary.boundary.slot" =
          k := by simp [η, hSlotυ, slot]
      simpa [hs] using
        (evalB_var (B := B) (σ := η)
          (x := "unary.boundary.slot")
          (by simpa [hs] using
            hlt.trans (by omega : 4 < B)))
    have eNextSlot :
        (Expr.add
          (.var "unary.boundary.slot")
          (.lit 1)).evalB B η =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eSlot
          (evalB_lit (by omega : 1 < B))
          (by simpa only [Bop.apply_add]
            using (by omega : k + 1 < B)))
    let θ := η.setVar "unary.boundary.slot"
      (k + 1)
    have rSlot : Run B
        (.assign "unary.boundary.slot"
          (.add (.var "unary.boundary.slot")
            (.lit 1)))
        η θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNextSlot
    have rBody := rGate.seq
      (rCursor.seq rSlot)
    have hPreparedθ : Prepared C hM
        coordinate θ := by
      refine ⟨?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · rw [rBody.frame_var
          "unary.boundary.coordinate"
            (by decide)]
        exact hCoordρ
      · rw [rBody.frame_var
          "unary.boundary.exact0"
            (by decide)]
        exact he0ρ
      · rw [rBody.frame_var
          "unary.boundary.exact1"
            (by decide)]
        exact he1ρ
      · rw [rBody.frame_var
          "unary.boundary.exactM"
            (by decide)]
        exact heMρ
      · rw [rBody.frame_var
          "unary.boundary.rawOutput"
            (by decide)]
        exact hRawOutputρ
      · rw [rBody.frame_var
          "unary.boundary.base0"
            (by decide)]
        exact hb0ρ
      · rw [rBody.frame_var
          "unary.boundary.base1"
            (by decide)]
        exact hb1ρ
      · rw [rBody.frame_var
          "unary.boundary.base2"
            (by decide)]
        exact hb2ρ
    have hRawθ : RawSourceDescriptorArrays
        C θ := by
      rcases hRawρ with ⟨hk, ha0,
        ha1, ho⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [rBody.frame_arr "raw.kind"
          (by decide)]; exact hk
      · rw [rBody.frame_arr "raw.arg0"
          (by decide)]; exact ha0
      · rw [rBody.frame_arr "raw.arg1"
          (by decide)]; exact ha1
      · rw [rBody.frame_arr "raw.output"
          (by decide)]; exact ho
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, hPreparedθ,
        hRawθ, ?_, ?_⟩
      · rw [rBody.frame_var
          "unary.boundary.slot.limit"
            (by decide)]
        exact hLimitρ
      · simp [θ, η, address, hNextAddress]
      · simpa [θ, η,
          hNextAddress,
          LabelBoolGatePrefixes]
          using hPrefixυ
      · simpa [θ, η, hinυ] using hinρ
      · simpa [θ, η, houtυ] using houtρ
    exact ⟨θ,
      by simpa [boundaryRowBody]
        using rBody,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "unary.boundary.slot" ≤ 4 :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "unary.boundary.slot.limit" = 4 :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "unary.boundary.slot"
    "unary.boundary.slot.limit"
    I 4 47 (by omega : 4 < B)
    hle hcount hstep
  have hpre : I
      (σ.setVar "unary.boundary.slot" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hLimitσ
    · simpa [Env.setVar] using hCursorσ
    · simpa [Env.setVar,
        LabelBoolGatePrefixes]
        using hPrefixσ
    · simpa [Env.setVar, Prepared]
        using hPreparedσ
    · simpa [Env.setVar,
        RawSourceDescriptorArrays]
        using hRawσ
  obtain ⟨τ, hr, hIτ, hSlotτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, hCursorτ, hPrefixτ,
      hPreparedτ, hRawτ,
      hinτ, houtτ⟩
  have hNext :
      boundaryReference N M gates
        coordinate.val 0 + 4 =
      boundaryReference N M gates
        (coordinate.val + 1) 0 := by
    simp [boundaryReference]
    omega
  exact ⟨τ,
    by simpa [emitCorrectedBoundaryRow]
      using hr,
    by simpa [hSlotτ, hNext]
      using hPrefixτ,
    by simpa [hSlotτ, hNext]
      using hCursorτ,
    hSlotτ, hPreparedτ.1,
    hRawτ, hinτ, houtτ⟩

end StrongSpernerCorrectedBoundaryRowRAM
end FairDivision.FE.Hardness
