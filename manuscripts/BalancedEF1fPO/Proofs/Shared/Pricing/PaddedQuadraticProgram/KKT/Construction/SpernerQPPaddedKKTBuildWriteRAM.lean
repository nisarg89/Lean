import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskFlatDataBuilder
import ArithmeticPrograms.LinearProgramming.LaxProgramRamWriter
import Mathlib.Tactic

/-!
# Compose the costed FE LP data builder with canonical tape emission

Once a uniform indexed selector fills the rational array, the pinned Lax
writer emits exactly the program that the selector described. The array
builder retains the detected active-row mask, and its output tape stays
unchanged when the concrete indexed selector contains no write instruction.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTBuildWriteRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.LinearProgram
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamEllipsoidStep
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization
open FairDivision.FE

/-- The generic array fill adds no output instruction to its selector. -/
theorem build_noWrite (selector : Com) (hs : selector.NoWrite) :
    (Lax109476Proofs.RamBuildVector.build "fe.lp" selector).NoWrite := by
  simp [Lax109476Proofs.RamBuildVector.build,
    Lax109476Proofs.RamBuildVector.loop,
    Lax109476Proofs.RamBuildVector.step,
    Lax109476Proofs.RamBuildVector.coordinate,
    Lax109476Proofs.RamZeroArray.zeroRationalArray,
    Lax109476Proofs.RamZeroArray.fillConstant,
    Lax109476Proofs.RamRationalArrays.storeReduced,
    Lib.Fill.put, Com.NoWrite, hs]

theorem buildAndWrite_spec {r s : ℕ}
    (q : SpernerQPPaddedKKTQuery) (P : Program ℚ r s)
    (B M selectorCost : ℕ) (selector : Com)
    (hB : 1 < B)
    (hNB : (flatProgramData P).length < B)
    (hMB : M < B)
    (hheight : ∀ a ∈ flatProgramData P, Height a M)
    (hselector : ∀ i : Fin (flatProgramData P).length,
      Spec B
        (fun σ => SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
          σ.vars "build.i" = i.val ∧
          σ.vars "build.count" = (flatProgramData P).length)
        selector
        (fun _ τ => SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q τ ∧
          FractionOutput ((flatProgramData P).get i) τ)
        selectorCost)
    (hiFrame : "build.i" ∉ selector.wvars)
    (hnFrame : "build.count" ∉ selector.wvars)
    (haFrame : ∀ suffix ∈ Lax109476Proofs.RamCopy.suffixes,
      "fe.lp" ++ suffix ∉ selector.warrs)
    (hNoWrite : selector.NoWrite) :
    Spec B
      (fun σ => SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        Extents "fe.lp" (flatProgramData P).length σ ∧
        σ.vars "build.count" = (flatProgramData P).length)
      (.seq
        (Lax109476Proofs.RamBuildVector.build "fe.lp" selector)
        (writeProgramFromFlatArray "fe.lp" r s))
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram P)
      ((selectorCost + 91) * (flatProgramData P).length + 38) := by
  have hLength : (flatProgramData P).length = r * s + r + s :=
    flatProgramData_length P
  intro σ hσ
  obtain ⟨τ₁, hr₁, hq₁, hrep₁, _⟩ :=
    (SpernerQPPaddedKKTMaskFlatDataBuilder.buildMaskedFlatProgramData_spec
      q P B M selectorCost selector hB hNB hMB hheight
      hselector hiFrame hnFrame haFrame) σ hσ
  obtain ⟨τ₂, hr₂, hout₂⟩ :=
    (writeProgramFromFlatArray_spec P B M "fe.lp"
      hB hMB (by rw [← hLength]; exact hNB) hheight) τ₁ hrep₁
  refine ⟨τ₂, ?_, ?_⟩
  · have hr := hr₁.seq hr₂
    have hCost :
        (selectorCost + 56) * (flatProgramData P).length + 26 +
          (35 * (r * s + r + s) + 12) =
        (selectorCost + 91) * (flatProgramData P).length + 38 := by
      rw [hLength]
      ring
    exact hr.mono hCost.le
  · change τ₂.out = σ.out ++ Lax109476.RationalEncoding.encodeProgram P
    rw [hout₂, hr₁.out_eq (build_noWrite selector hNoWrite)]

end FairDivision.FE.SpernerQPPaddedKKTBuildWriteRAM
