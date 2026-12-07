import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetVertexLoopRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketCounts
import Lax109476Proofs.RamAutomaticLayout

/-!
# One graph-independent FE threshold-answer vertex traversal

The existing per-vertex proof already uses a command whose `_G` and `_hG`
arguments are ignored. This module exposes that fact in the command's type:
its syntax depends only on the market scale, while the source graph is kept
solely in the invariant and correctness theorem. At the fixed release scale,
the resulting command and its automatic compiler layout are closed terms.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open LiteralBitEmitterRAM

/-- The actual one-vertex command, with no graph or admissibility
argument in its program text. -/
def uniformThresholdVertexStep (s : ThresholdMarketScale) : Com :=
  .seq (.assign "scan.base"
    (.get "hz.highBases" (.var "answer.i")))
    (.seq (.assign "scan.limit" (.lit s.highGoods))
      (.seq emitThresholdCoordinate
        (.assign "answer.i"
          (.add (.var "answer.i") (.lit 1)))))

/-- The manuscript's vertex command is definitionally the graph-free
command above; the graph is used only to prove its array invariant. -/
theorem emitThresholdVertexStep_eq_uniform
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible) :
    s.emitThresholdVertexStep G hG =
      uniformThresholdVertexStep s := rfl

/-- A single counted traversal command for every graph size. The vertex
count is a runtime register prepared by the graph table producer. -/
def uniformEmitAllThresholdVertices (s : ThresholdMarketScale) : Com :=
  .seq (.assign "answer.i" (.lit 0))
    (.while (.lt (.var "answer.i")
      (.var "answer.count"))
      (uniformThresholdVertexStep s))

theorem emitAllThresholdVertices_eq_uniform
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible) :
    s.emitAllThresholdVertices G hG =
      uniformEmitAllThresholdVertices s := rfl

/-- The existing exact prefix-invariant proof is now stated for a
program independent of the graph and its admissibility witness. -/
theorem uniformEmitAllThresholdVertices_spec
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B M : ℕ) (p : Fin (s.marketSize G) → ℚ)
    (hM : 1 ≤ M)
    (hB₀ : 2 * M ^ 2 + 3 < B)
    (hB₁ : 2 * (2 * M * M) ^ 2 + 3 < B)
    (hB₂ : 2 * (2 * M * M * M) ^ 2 + 3 < B)
    (hN : s.marketSize G < B)
    (hnB : n < B)
    (hp : ∀ g, Height (p g) M)
    (hlower : Height s.lowerEndpoint M)
    (hscale : Height (2 * (s.k : ℚ)) M) :
    Spec B
      (fun σ =>
        Represents "hz.price" (List.ofFn p) σ ∧
        σ.arrs "hz.highBases" = s.highBlockBaseArray G ∧
        CoordinateConstants s σ ∧
        σ.vars "answer.count" = n)
      (uniformEmitAllThresholdVertices s)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (thresholdAnswerBits
            (s.decodeThresholdOffsetRat G hG p)) ∧
        τ.vars "answer.i" = n)
      ((s.vertexInstructionBudget M + 4) * n + 6) := by
  rw [← emitAllThresholdVertices_eq_uniform s G hG]
  exact s.emitAllThresholdVertices_spec G hG B M p
    hM hB₀ hB₁ hB₂ hN hnB hp hlower hscale

/-- The released FE certificate uses this one closed program text. -/
def releaseThresholdVertexTraversal : Com :=
  uniformEmitAllThresholdVertices claimThreeReleaseScale

/-- Automatic allocation for every register and array name used by the
closed traversal command. -/
def releaseThresholdVertexLayout :
    Lax808846Proofs.Compile.Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout
    releaseThresholdVertexTraversal

theorem releaseThresholdVertexLayout_ok :
    Lax808846Proofs.Compile.Com.Ok releaseThresholdVertexLayout
      releaseThresholdVertexTraversal := by
  exact Lax109476Proofs.RamAutomaticLayout.layout_ok
    releaseThresholdVertexTraversal

/-- Fixed-scale source behavior for the single release program, for all
admissible source graphs and represented HZ prices. -/
theorem releaseThresholdVertexTraversal_spec
    {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible)
    (B M : ℕ)
    (p : Fin (claimThreeReleaseScale.marketSize G) → ℚ)
    (hM : 1 ≤ M)
    (hB₀ : 2 * M ^ 2 + 3 < B)
    (hB₁ : 2 * (2 * M * M) ^ 2 + 3 < B)
    (hB₂ : 2 * (2 * M * M * M) ^ 2 + 3 < B)
    (hN : claimThreeReleaseScale.marketSize G < B)
    (hnB : n < B)
    (hp : ∀ g, Height (p g) M)
    (hlower : Height claimThreeReleaseScale.lowerEndpoint M)
    (hscale : Height (2 * (claimThreeReleaseScale.k : ℚ)) M) :
    Spec B
      (fun σ =>
        Represents "hz.price" (List.ofFn p) σ ∧
        σ.arrs "hz.highBases" =
          claimThreeReleaseScale.highBlockBaseArray G ∧
        CoordinateConstants claimThreeReleaseScale σ ∧
        σ.vars "answer.count" = n)
      releaseThresholdVertexTraversal
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (thresholdAnswerBits
            (claimThreeReleaseScale.decodeThresholdOffsetRat
              G hG p)) ∧
        τ.vars "answer.i" = n)
      ((claimThreeReleaseScale.vertexInstructionBudget M + 4) * n + 6) := by
  exact uniformEmitAllThresholdVertices_spec
    claimThreeReleaseScale G hG B M p
    hM hB₀ hB₁ hB₂ hN hnB hp hlower hscale

end ThresholdMarketScale
end FairDivision.FE.Hardness
