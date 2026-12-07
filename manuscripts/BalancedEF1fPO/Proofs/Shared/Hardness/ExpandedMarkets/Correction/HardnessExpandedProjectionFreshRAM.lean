import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedProjectionFreshInputRAM
import Lax109476Proofs.RamZeroArray
import Lax109476Proofs.RamEllipsoidUpdate
import Mathlib.Tactic

/-!
# Initialized cutoff, support filter and retained projection

A single literal program reads the raw copied-allocation record, computes
copy-zero normalized cutoff prices, classifies all permitted source edges,
and calculates the exact retained source matrix. The output is the shared
recovery input, including the calculated 144d column cap in metadata cell
zero. Every other metadata cell is canonical zero.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ProjectionFreshRAM

open ProjectionFreshInputRAM
open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamEllipsoidUpdate (represents_frame)
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE.RAMArrayLengthPreservation

/-- The only nonzero metadata cell is the manuscript's column cap. -/
def metadataProgram : Com :=
  .seq (.assign "vec.n" (.var "fe.n"))
  (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray "projection.metadata")
  (.seq (.assign "vec.i" (.lit 0))
  (.seq (.assign "rat.s" (.lit 0))
  (.seq (.assign "rat.n" (.mul (.lit 144) (.var "fe.d")))
    (.seq (.assign "rat.d" (.lit 1)) (storeReduced "projection.metadata"))))))

def metadataCost (n : ℕ) := 33 * n + 43

theorem metadata_list (a : Input) :
    (List.replicate a.n (0 : ℚ)).set 0 (144 * a.d : ℕ) = List.ofFn (metadata a) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    by_cases hi0 : i = 0 <;> simp [metadata, hi0, eq_comm]

theorem metadata_spec (a : Input) (B : ℕ) (hB : 144 < B)
    (hnB : a.n < B) (hdB : 144 * a.d + 1 < B) :
    Spec B (fun σ => σ.vars "fe.n" = a.n ∧ σ.vars "fe.d" = a.d ∧
      (σ.arrs "projection.metadata.s").length = a.n ∧
      (σ.arrs "projection.metadata.n").length = a.n ∧
      (σ.arrs "projection.metadata.d").length = a.n)
      metadataProgram (fun _ τ => Represents "projection.metadata" (List.ofFn (metadata a)) τ)
      (metadataCost a.n) := by
  have hZero := Lax109476Proofs.RamZeroArray.zeroRationalArray_spec B a.n
    "projection.metadata" hnB (by omega)
  let capValue : ℕ := 144 * a.d
  have hCapB : capValue < B := by dsimp [capValue]; omega
  have hDB : a.d < B := by
    have hd : a.d ≤ capValue := by dsimp [capValue]; omega
    exact hd.trans_lt hCapB
  have hStore := storeReduced_spec B "projection.metadata" (List.replicate a.n 0)
    (capValue : ℚ) 0 (by simpa using a.sourcePositive) (by omega) (by omega)
    (by simpa using hCapB) (by simp; omega)
  intro σ ⟨hN, hD, hs, hn, hd⟩
  let ready := σ.setVar "vec.n" a.n
  have hSetN : Run B (.assign "vec.n" (.var "fe.n")) σ ready 2 :=
    Run.assign (evalB_var_iff.mpr ⟨hN.symm, hN ▸ hnB⟩)
  obtain ⟨υ, hClear, hZeros, _, _⟩ := hZero ready ⟨hs, hn, hd, by simp [ready]⟩
  let first := υ.setVar "vec.i" 0
  let sign := first.setVar "rat.s" 0
  let numerator := sign.setVar "rat.n" capValue
  let denominator := numerator.setVar "rat.d" 1
  have hSetI : Run B (.assign "vec.i" (.lit 0)) υ first 2 :=
    Run.assign (evalB_lit_iff.mpr ⟨rfl, by omega⟩)
  have hSetS : Run B (.assign "rat.s" (.lit 0)) first sign 2 :=
    Run.assign (evalB_lit_iff.mpr ⟨rfl, by omega⟩)
  have hDsign := ((hSetN.seq (hClear.seq (hSetI.seq hSetS))).frame_var "fe.d" (by decide)).trans hD
  have hDval : (Expr.var "fe.d").evalB B sign = some a.d :=
    evalB_var_iff.mpr ⟨hDsign.symm, hDsign ▸ hDB⟩
  have hSetCap : Run B (.assign "rat.n" (.mul (.lit 144) (.var "fe.d"))) sign numerator 4 :=
    Run.assign (evalB_bin_iff.mpr ⟨144, a.d, evalB_lit_iff.mpr ⟨rfl, hB⟩, hDval, rfl, hCapB⟩)
  have hSetD : Run B (.assign "rat.d" (.lit 1)) numerator denominator 2 :=
    Run.assign (evalB_lit_iff.mpr ⟨rfl, by omega⟩)
  have hFraction : FractionOutput (capValue : ℚ) denominator := by
    simp [FractionOutput, fractionValue, denominator, numerator, sign]
  obtain ⟨τ, hWrite, hMetadata⟩ := hStore denominator
    ⟨hZeros, by simp [denominator, numerator, sign, first], hFraction⟩
  refine ⟨τ, ?_, ?_⟩
  · have hr := hSetN.seq (hClear.seq (hSetI.seq (hSetS.seq (hSetCap.seq (hSetD.seq hWrite)))))
    apply (show Run B metadataProgram σ τ _ from hr).mono
    unfold metadataCost
    omega
  · rw [← metadata_list]
    exact hMetadata

def writerHeight (a : Input) (H : ℕ) : ℕ :=
  max (max H (H * H))
    (max (ProjectionEntryRAM.entryHeight a.k a.T H) (144 * a.d + 1))

def emit : Com :=
  .seq (.assign "fe.a" (.var "fe.n"))
  (.seq (.assign "fe.a2" (.var "fe.n2"))
    (FairDivision.FE.RationalSquareDataWriterRAM.program
      "fe.source.u" "fe.recovery.Y" "fe.recovery.q" "projection.metadata"))

def program : Com :=
  .seq ProjectionFreshInputRAM.program
  (.seq SourceCutoffPriceVectorRAM.program
  (.seq RecoveryAllowedTableRAM.buildAllowedTable
  (.seq RetainedProjectionFromAllocationRAM.program
    (.seq metadataProgram emit))))

def programCost (a : Input) (H : ℕ) :=
  ProjectionFreshInputRAM.programCost a H + SourceCutoffPriceVectorRAM.programCost a.n H +
    (51 * (a.n * a.n) + 6) +
    RetainedProjectionFromAllocationRAM.programCost a.n a.k a.T H +
    metadataCost a.n + 4 + FairDivision.FE.RationalSquareDataWriterRAM.cost a.n

/-- Coordinate heights needed by the shared output serializer. -/
theorem output_heights (a : Input) (H : ℕ) (hH : 1 ≤ H)
    (hu : ∀ i g, Height (a.u i g) H) (hx : ∀ i g, Height (a.x i g) H)
    (hp : ∀ g, Height (a.p g) H) (hb : Height a.bmax H) (_hrho : Height a.rho H) :
    (∀ i g, Height ((result a).market.1.values i g) (writerHeight a H)) ∧
    (∀ i g, Height ((result a).market.1.allocation i g) (writerHeight a H)) ∧
    (∀ i, Height ((result a).alpha i) (writerHeight a H)) ∧
    (∀ i, Height ((result a).xi i) (writerHeight a H)) := by
  refine ⟨fun i g => height_mono _ (hu i g)
    ((Nat.le_max_left H (H * H)).trans (Nat.le_max_left _ _)), ?_, ?_, ?_⟩
  · intro i g
    have hY := RetainedProjectionMatrixRAM.target_height
      (d := a.d) a.u (sourcePrices a) a.x hH hx (finProdFinEquiv (i, g))
    apply height_mono _ (by simpa [result, retained, RetainedProjectionMatrixRAM.target] using hY)
    exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  · intro g
    have hq := NormalizedPriceEntryRAM.cutoff_height a.p a.bmax a.rho
      (expandedGoodCode a.n a.k a.T a.d (.inl (.inl (g, ⟨0, a.copiesPositive⟩)))) hH (hp _) hb
    apply height_mono _ (by simpa [result, sourcePrices,
      SourceCutoffPriceVectorRAM.sourcePrices, expandedSourceCutoffPriceRat] using hq)
    exact (Nat.le_max_right H (H * H)).trans (Nat.le_max_left _ _)
  · intro i
    change Height (metadata a i) (writerHeight a H)
    unfold metadata
    split_ifs
    · exact height_mono _ (height_nat (144 * a.d) (144 * a.d + 1) (by omega) (by omega))
        ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
    · exact height_mono _ height_zero (by
        have h := (Nat.le_max_left H (H * H)).trans
          (Nat.le_max_left (max H (H * H))
            (max (ProjectionEntryRAM.entryHeight a.k a.T H) (144 * a.d + 1)))
        exact hH.trans h)

/-- Fresh raw record to the exact shared source-recovery tape.
All numerical premises are discharged by the following resources file. -/
theorem from_initEnv (a : Input) (B H : ℕ) (hH : 1 ≤ H) (hHB : H < B)
    (hHeader : HeaderBound a B) (hLength : (words a).length < B)
    (hWords : ∀ u ∈ words a, u ≤ H)
    (hDim : ProjectionTermIndexRAM.DimensionBound a.n a.k a.T B)
    (hSourceDim : a.n * a.n + a.n + 1 < B)
    (hCount : ProjectionTermOrder.count a.k a.T < B) (hT : 2 * a.T + 1 < B)
    (hPriceDim : agents a + a.n + a.k + a.n * a.k + 1 < B)
    (hMultiply : 2 * H ^ 2 + 3 < B) (hCompare : 2 * (H * H) ^ 2 + 3 < B)
    (hSum : 2 * (ProjectionSumRAM.operandHeight a.k a.T H) ^ 2 + 3 < B)
    (hProduct : 2 * (ProjectionEntryRAM.operandHeight a.k a.T H) ^ 2 + 3 < B)
    (hWriter : writerHeight a H < B) (hConstant : 144 < B) :
    Spec B (fun σ => σ = initEnv (extent a) ((words a).length :: words a)) program
      (fun _ τ => τ.out = CommonPriceInputRAM.words (result a)) (programCost a H) := by
  have hB : 4 < B := by omega
  have hu := CommonLPFreshQueryResources.matrix_height a.u
    (fun u hu => hWords u (by simp [words, hu]))
  have hx := CommonLPFreshQueryResources.matrix_height a.x
    (fun u hu => hWords u (by simp [words, hu]))
  have hp := FairDivision.FE.rationalPareto_encodeVector_height a.p H
    (fun u hu => hWords u (by simp [words, hu]))
  have hSc := FairDivision.FE.rationalPareto_encodeVector_height (scalarVector a) H
    (fun u hu => hWords u (by rw [scalarVector_words] at hu; simp [words, hu, List.mem_append]))
  have hb : Height a.bmax H := by simpa [scalarVector] using hSc 0
  have hrho : Height a.rho H := by simpa [scalarVector] using hSc 1
  have hq (g : Fin a.n) : Height (sourcePrices a g) (H * H) := by
    simpa [sourcePrices, SourceCutoffPriceVectorRAM.sourcePrices, expandedSourceCutoffPriceRat] using
      NormalizedPriceEntryRAM.cutoff_height a.p a.bmax a.rho
        (expandedGoodCode a.n a.k a.T a.d (.inl (.inl (g, ⟨0, a.copiesPositive⟩))))
        hH (hp _) hb
  have hLoad := ProjectionFreshInputRAM.from_initEnv a B H hB hHB hH hHeader hLength hWords
  have hQ := SourceCutoffPriceVectorRAM.program_spec (d := a.d) a.p a.bmax a.rho
    ⟨0, a.copiesPositive⟩ B hH hp hb hrho hPriceDim hMultiply hCompare
  have hHQ : H * H < B := by
    have hSquare : H * H ≤ (H * H) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
    omega
  have hAllowed := RecoveryAllowedTableRAM.buildAllowedTable_spec a.sourcePositive a.u (sourcePrices a)
    a.nonnegative B (by omega) hSourceDim hHB hHQ hu hq
  have hY := RetainedProjectionFromAllocationRAM.program_spec (d := a.d)
    a.sourcePositive a.copiesPositive a.u (sourcePrices a) a.x B hH hx
    hDim hSourceDim hCount hT hSum hProduct
  have hnB : a.n < B := by omega
  have hn2B : a.n * a.n < B := by omega
  have hMetadata := metadata_spec a B hConstant hnB (by
    have h := (Nat.le_max_right (ProjectionEntryRAM.entryHeight a.k a.T H)
      (144 * a.d + 1)).trans
      (Nat.le_max_right (max H (H * H))
        (max (ProjectionEntryRAM.entryHeight a.k a.T H) (144 * a.d + 1)))
    exact h.trans_lt hWriter)
  obtain ⟨hUOut, hYOut, hQOut, hMOut⟩ := output_heights a H hH hu hx hp hb hrho
  have hWrite := FairDivision.FE.RationalSquareDataWriterRAM.program_spec (result a)
    "fe.source.u" "fe.recovery.Y" "fe.recovery.q" "projection.metadata" B (writerHeight a H)
    (by omega) hWriter hSourceDim hUOut hYOut hQOut hMOut
  intro σ hInit
  have initialCapacity {K : ℕ} {c : Com} {δ : Env} (hr : Run B c σ δ K) (port : String) :
      (δ.arrs port).length = extent a port := by
    rw [run_array_length hr port, hInit]
    simp [initEnv]
  obtain ⟨υ, hInput, ⟨hUυ, hXυ, hPυ, hBυ, hRhoυ, hDimsυ⟩, _, hOutυ⟩ := hLoad σ hInit
  rcases hDimsυ with ⟨hnυ, hkυ, hTυ, hdυ, haυ, _, hn2υ, hcυ⟩
  obtain ⟨η, hCutoff, hQη, hnη, haη, hkη⟩ := hQ υ
    ⟨hPυ, hBυ, hRhoυ,
      (initialCapacity hInput "fe.recovery.q.s").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays, priceArrays, scalarArrays, sourceVectorArrays]),
      (initialCapacity hInput "fe.recovery.q.n").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays, priceArrays, scalarArrays, sourceVectorArrays]),
      (initialCapacity hInput "fe.recovery.q.d").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays, priceArrays, scalarArrays, sourceVectorArrays]),
      hnυ, haυ, hkυ, hcυ⟩
  have hToQ := hInput.seq hCutoff
  have hUη := represents_frame hCutoff "fe.source.u" _ hUυ
    (by decide) (by decide) (by decide)
  have hn2η := (hCutoff.frame_var "fe.n2" (by decide)).trans hn2υ
  obtain ⟨θ, hClassify, hAllowedθ, hUθ, hQθ, hnθ, _⟩ := hAllowed η
    ⟨⟨hUη, hQη, hnη, hn2η⟩,
      (initialCapacity hToQ "fe.allowed").trans (by simp [extent])⟩
  have hFromInput := hCutoff.seq hClassify
  have hToAllowed := hInput.seq hFromInput
  have hXθ := represents_frame hFromInput "fe.recovery.x" _ hXυ
    (by decide) (by decide) (by decide)
  obtain ⟨ξ, hRetain, hYξ, _, _, hDimsξ⟩ := hY θ
    ⟨hXθ, hAllowedθ,
      (initialCapacity hToAllowed "fe.recovery.Y.s").trans (by simp [extent, resultArrays]),
      (initialCapacity hToAllowed "fe.recovery.Y.n").trans (by simp [extent, resultArrays]),
      (initialCapacity hToAllowed "fe.recovery.Y.d").trans (by simp [extent, resultArrays]),
      (hClassify.frame_var "fe.a" (by decide)).trans haη, hnθ,
      (hClassify.frame_var "fe.k" (by decide)).trans hkη,
      (hFromInput.frame_var "fe.T" (by decide)).trans hTυ⟩
  have hToRetained := hToAllowed.seq hRetain
  have hdξ := ((hFromInput.seq hRetain).frame_var "fe.d" (by decide)).trans hdυ
  obtain ⟨ζ, hMeta, hMetaζ⟩ := hMetadata ξ
    ⟨hDimsξ.2.1, hdξ,
      (initialCapacity hToRetained "projection.metadata.s").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays, priceArrays, scalarArrays, sourceVectorArrays]),
      (initialCapacity hToRetained "projection.metadata.n").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays, priceArrays, scalarArrays, sourceVectorArrays]),
      (initialCapacity hToRetained "projection.metadata.d").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays, priceArrays, scalarArrays, sourceVectorArrays])⟩
  have hnζ := (hMeta.frame_var "fe.n" (by decide)).trans hDimsξ.2.1
  have hn2ζ := (hMeta.frame_var "fe.n2" (by decide)).trans hDimsξ.2.2.1
  let readyA := ζ.setVar "fe.a" a.n
  let ready := readyA.setVar "fe.a2" (a.n * a.n)
  have hSetA : Run B (.assign "fe.a" (.var "fe.n")) ζ readyA 2 :=
    Run.assign (evalB_var_iff.mpr ⟨hnζ.symm, hnζ ▸ hnB⟩)
  have hn2ready : readyA.vars "fe.n2" = a.n * a.n := by simpa [readyA] using hn2ζ
  have hSetA2 : Run B (.assign "fe.a2" (.var "fe.n2")) readyA ready 2 :=
    Run.assign (evalB_var_iff.mpr ⟨hn2ready.symm, hn2ready ▸ hn2B⟩)
  have hWriteDims := hSetA.seq hSetA2
  have hBeforeWrite := hMeta.seq hWriteDims
  have hFromClassify := hRetain.seq hBeforeWrite
  have hUReady := represents_frame hFromClassify "fe.source.u" _ hUθ
    (by decide) (by decide) (by decide)
  have hQReady := represents_frame hFromClassify "fe.recovery.q" _ hQθ
    (by decide) (by decide) (by decide)
  have hYReady := represents_frame hBeforeWrite "fe.recovery.Y" _ hYξ
    (by decide) (by decide) (by decide)
  have hResultAgents : (result a).market.1.agents = a.n := rfl
  obtain ⟨τ, hEmit, hOut⟩ := hWrite ready
    ⟨hUReady, hYReady, hQReady, hMetaζ,
      by simp [ready, readyA, hResultAgents], by simp [ready, hResultAgents]⟩
  have hEmitRun := hSetA.seq (hSetA2.seq hEmit)
  have hRun := hInput.seq (hCutoff.seq (hClassify.seq (hRetain.seq (hMeta.seq hEmitRun))))
  refine ⟨τ, ?_, ?_⟩
  · apply (show Run B program σ τ _ from hRun).mono
    simp only [programCost, hResultAgents]
    omega
  · have hOutReady : ready.out = [] :=
      ((hCutoff.seq (hClassify.seq hFromClassify)).out_eq (by decide)).trans hOutυ
    simpa only [hOutReady, List.nil_append] using hOut

end FairDivision.FE.Hardness.ProjectionFreshRAM
