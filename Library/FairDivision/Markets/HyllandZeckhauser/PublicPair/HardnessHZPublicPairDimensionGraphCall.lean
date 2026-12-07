import ArithmeticPrograms.Machines.FiniteTM2Polytime
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitDimensionGraphTM2
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairSentinelProductExecution
import Lax218471Proofs.OutputBounds

/-! The fixed graph subroutine for the dimension-prefixed source/answer product.
 -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairDimensionGraphCall

open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open Lax218471.Subroutine Lax218471.Programs
open Lax218471.PolynomialTime
open HZBooleanPairProductProgram
open HZBooleanPairSentinelProductProgram
open HZBooleanPairSymbolDelimiter
open CircuitDimensionGraphRAMExecution

def dimensionGraphCallRelation :
    Unit → List Symbol → List Symbol → Prop :=
  fun _ => Graph
    (fun bits : List Bool => encode (bitWords bits))
    (fun graph : List ℕ => encode graph)
    totalDimensionGraphOutputWords

noncomputable def dimensionGraphCallLibrary :
    ∀ i : Unit,
      Nonempty (Implementation (dimensionGraphCallRelation i)) := by
  intro _
  exact ⟨Lax218471Proofs.OutputBounds.implementation
    CircuitDimensionGraphTM2.allWordDimensionGraphTM2⟩

/-- The same concrete graph subroutine, including all private alphabets. -/
noncomputable def dimensionGraphCallFiniteLibrary :
    ∀ i : Unit, Nonempty (FairDivision.Optimization.FiniteTM2.FiniteImplementation
      (dimensionGraphCallRelation i)) := by
  intro _
  exact CircuitDimensionGraphTM2.allWordDimensionGraph_finitePolytime.graph_realizable

/-- The fixed product program is independent of the graph subroutine's
implementation; this trace instantiates it with the dimension-prefixed
machine. -/
theorem dimensionGraphProduct_exec
    (source answer : List Bool)
    (size : ℕ)
    (hsource : (encode (bitWords source)).length ≤ size)
    (hgraph :
      (encode (totalDimensionGraphOutputWords source)).length ≤ size) :
    let a := encode (bitWords source)
    let b := encode (bitWords answer)
    let g := encode (totalDimensionGraphOutputWords source)
    Executes dimensionGraphCallRelation size
      sourceGraphAnswerSentinelProduct
      (store none
        (encode (bitWords source ++ 2 :: bitWords answer))
        [] [] [] [] [] [] [] [])
      (store none [] [] [] [] [] [] [] []
        (tripleSymbols source
          (totalDimensionGraphOutputWords source) answer))
      (21 * a.length + 16 * b.length +
        8 * g.length + 38) := by
  let a := encode (bitWords source)
  let b := encode (bitWords answer)
  let g := encode (totalDimensionGraphOutputWords source)
  let σ := store none
    (encode (bitWords source ++ 2 :: bitWords answer))
    [] [] [] [] [] [] [] []
  let υ := store none [] [] [] a a b.reverse [] [] []
  let θ := store none [] [] [] g a b.reverse [] [] []
  let τ := store none [] [] [] [] [] [] [] []
    (tripleSymbols source
      (totalDimensionGraphOutputWords source) answer)
  have hsplit : Executes dimensionGraphCallRelation size
      splitSentinelAndRestore σ υ
      (13 * a.length + 4 * b.length + 17) := by
    simpa [σ, υ, a, b] using
      splitSentinelAndRestore_exec
        dimensionGraphCallRelation size source answer
  have hcall : Executes dimensionGraphCallRelation size
      (.call () .source) υ θ 1 := by
    have hrel : dimensionGraphCallRelation () a g :=
      ⟨source, rfl, rfl⟩
    have h := Executes.call (R := dimensionGraphCallRelation) (size := size)
      () Port.source υ g hrel hsource hgraph
    convert h using 1
    simp only [υ, θ, store]
    congr 1
    funext port
    cases port <;> rfl
  have hassemble : Executes dimensionGraphCallRelation size
      assembleTriple θ τ
      (8 * a.length + 12 * b.length +
        8 * g.length + 20) := by
    simpa [θ, τ, a, b, g,
      tripleSymbols, List.append_assoc] using
      assembleTriple_exec dimensionGraphCallRelation
        size a g b
  have hrun := hsplit.seq (hcall.seq hassemble)
  have hclock : (13 * a.length + 4 * b.length + 17) +
      (1 + (8 * a.length + 12 * b.length + 8 * g.length + 20)) =
        21 * a.length + 16 * b.length + 8 * g.length + 38 := by omega
  rw [hclock] at hrun
  exact hrun

end HZPublicPairDimensionGraphCall
end FairDivision.FE.Hardness
