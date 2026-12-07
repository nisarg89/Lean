import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedGraphWordTotalRAM
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Fixed dimension-carried graph-length HZ answer decoder

The decoder consumes the two original circuit dimensions and the
public graph-only length cell. A zero graph length returns the empty
default before parsing any graph or HZ answer record. A positive graph
length writes the two dimensions, then invokes the shared total
admissibility-guarded graph/HZ answer backend. Thus its accepted output
is the exact numeric request of the final assignment writer.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZDimensionGraphLengthDecoderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM
open HZGraphWordPreprocessorRAM
open HZGuardedGraphBackendRAM

/-- One fixed command for both producer acceptance and zero-graph
rejection. The graph length is consumed only as a guard; the graph
word itself remains on the input tape for the existing backend. -/
def dimensionGraphLengthGuardedDecoder
    (s : ThresholdMarketScale) : Com :=
  .seq startInput
    (.seq (.read "carry.source.count")
      (.seq (.read "carry.coord.count")
        (.seq (.read "graph.word.length")
          (.seq (.write (.var "carry.source.count"))
            (.seq (.write (.var "carry.coord.count"))
              (.ite (.lt (.lit 0)
                  (.var "graph.word.length"))
                (guardedGraphWordHZAnswerRAM s)
                .skip))))))

/-- Exact numeric producer output for a canonical graph and HZ suffix. -/
def dimensionGraphLengthInputWords
    {n : ℕ} (G : ThresholdGraph n)
    (bits : List Bool) (d₀ d₁ : ℕ) : List ℕ :=
  d₀ :: d₁ ::
    (bitWords (thresholdGraphBits G)).length ::
      graphHZPhysicalPayload G bits

/-- The positive delimiter branch emits the two carried dimensions
followed by the total guarded threshold-answer output. -/
noncomputable def dimensionGraphLengthOutputWords
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)
    (bits : List Bool) (d₀ d₁ : ℕ) : List ℕ :=
  d₀ :: d₁ :: guardedThresholdAnswerWords s G bits

/-- Exact zero-delimiter default. The dimensions are carried to the
final writer, while the graph/HZ suffix remains unread. -/
theorem dimensionGraphLength_zero_spec
    (s : ThresholdMarketScale)
    (B d₀ d₁ : ℕ) (tail : List ℕ)
    (hB : 1 < B) :
    Spec B
      (fun σ =>
        σ.inp =
          (d₀ :: d₁ :: 0 :: tail).length ::
            d₀ :: d₁ :: 0 :: tail ∧
        σ.InpBounded B)
      (dimensionGraphLengthGuardedDecoder s)
      (fun σ τ =>
        τ.out = σ.out ++ [d₀, d₁] ∧
        τ.inp = tail)
      15 := by
  intro σ ⟨hinσ, hboundedσ⟩
  let xs := d₀ :: d₁ :: 0 :: tail
  have hd₀ : d₀ < B := hboundedσ d₀ (by
    rw [hinσ]
    simp [xs])
  have hd₁ : d₁ < B := hboundedσ d₁ (by
    rw [hinσ]
    simp [xs])
  obtain ⟨υ, hrStart, hinυ, _, _, _, _⟩ :=
    (startInput_spec B xs hB) σ
      ⟨by simpa [xs] using hinσ, hboundedσ⟩
  have hinυ' : υ.inp = d₀ :: d₁ :: 0 :: tail := by
    simpa [xs] using hinυ
  let θ : Env :=
    { υ.setVar "carry.source.count" d₀ with
      inp := d₁ :: 0 :: tail }
  have hrSource : Run B
      (.read "carry.source.count") υ θ 1 := by
    simpa [θ] using Run.read hinυ'
  let ρ : Env :=
    { θ.setVar "carry.coord.count" d₁ with
      inp := 0 :: tail }
  have hrCoord : Run B
      (.read "carry.coord.count") θ ρ 1 := by
    simpa [ρ] using
      (Run.read (show θ.inp = d₁ :: 0 :: tail by rfl))
  let ξ : Env :=
    { ρ.setVar "graph.word.length" 0 with inp := tail }
  have hrGraphLength : Run B
      (.read "graph.word.length") ρ ξ 1 := by
    simpa [ξ] using
      (Run.read (show ρ.inp = 0 :: tail by rfl))
  have hsourceξ : ξ.vars "carry.source.count" = d₀ := by
    rw [hrGraphLength.frame_var "carry.source.count" (by decide),
      hrCoord.frame_var "carry.source.count" (by decide)]
    simp [θ, Env.setVar]
  have hcoordξ : ξ.vars "carry.coord.count" = d₁ := by
    rw [hrGraphLength.frame_var "carry.coord.count" (by decide)]
    simp [ρ, Env.setVar]
  have hsourceEval :
      (Expr.var "carry.source.count").evalB B ξ =
        some d₀ :=
    evalB_var (by simpa [hsourceξ] using hd₀)
  let κ : Env := { ξ with out := ξ.out ++ [d₀] }
  have hrWriteSource : Run B
      (.write (.var "carry.source.count")) ξ κ 2 := by
    simpa [κ, Expr.size] using Run.write hsourceEval
  have hcoordκ : κ.vars "carry.coord.count" = d₁ := by
    simpa [κ] using hcoordξ
  have hcoordEval :
      (Expr.var "carry.coord.count").evalB B κ =
        some d₁ :=
    evalB_var (by simpa [hcoordκ] using hd₁)
  let «λ» : Env := { κ with out := κ.out ++ [d₁] }
  have hrWriteCoord : Run B
      (.write (.var "carry.coord.count")) κ «λ» 2 := by
    simpa [«λ», Expr.size] using Run.write hcoordEval
  have hzero : «λ».vars "graph.word.length" = 0 := by
    simp [«λ», κ, ξ, Env.setVar]
  have hcond :
      (Cond.lt (.lit 0)
        (.var "graph.word.length")).evalB B «λ» =
          some false := by
    simpa [hzero] using
      (evalB_condLt
        (evalB_lit (by omega : 0 < B))
        (evalB_var (B := B) (σ := «λ») (x := "graph.word.length")
          (by rw [hzero]; omega)))
  have hrSkip : Run B
      (.ite (.lt (.lit 0)
          (.var "graph.word.length"))
        (guardedGraphWordHZAnswerRAM s)
        .skip) «λ» «λ» 5 := by
    simpa [Cond.size, Expr.size] using
      (Run.ite_false
        (c := guardedGraphWordHZAnswerRAM s)
        hcond (Run.skip (B := B) (σ := «λ»)))
  have hr : Run B
      (dimensionGraphLengthGuardedDecoder s)
      σ «λ» 15 := by
    simpa [dimensionGraphLengthGuardedDecoder,
      Nat.add_assoc] using
      hrStart.seq (hrSource.seq
        (hrCoord.seq (hrGraphLength.seq
          (hrWriteSource.seq
            (hrWriteCoord.seq hrSkip)))))
  refine ⟨«λ», hr, ?_, rfl⟩
  simp [«λ», κ,
    hrGraphLength.out_eq (by decide),
    hrCoord.out_eq (by decide),
    hrSource.out_eq (by decide),
    hrStart.out_eq (by decide),
    List.append_assoc]

end HZDimensionGraphLengthDecoderRAM
end FairDivision.FE.Hardness
