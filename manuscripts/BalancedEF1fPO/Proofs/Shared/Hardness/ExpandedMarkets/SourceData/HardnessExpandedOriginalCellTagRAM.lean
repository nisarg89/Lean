import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedOriginalCoordinatesRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagReadRAM
import Mathlib.Tactic

/-!
# One original-agent/original-good FE category cell

Two copy-block divisions locate the source market cell, one bounded
array read retrieves its three-value tag, and one assignment installs
that tag for the public goods or chores table writer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedOriginalCellTagRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Fixed original-population cell category program. -/
def computeCellTag : Com :=
  .seq ExpandedOriginalCoordinatesRAM.decodeCoordinates
    (.seq ExpandedSourceTagReadRAM.readSourceTag
      (.assign "copy.tag" (.var "copy.srcTag")))

theorem computeCellTag_spec
    {n k : ℕ} (hk : 0 < k)
    (sourceTag : Fin n → Fin n → ℕ)
    (htag : ∀ i h, sourceTag i h ≤ 2)
    (i h : Fin n) (a c : Fin k)
    (B : ℕ)
    (hrowB : k * i.val + a.val < B)
    (hgoodB : k * h.val + c.val < B)
    (hnB : n < B) (hkB : k < B)
    (hcountB : n * n < B) (hthreeB : 2 < B) :
    Spec B
      (fun σ =>
        σ.arrs "source.tags" =
          sourceTagArrayWords sourceTag ∧
        σ.vars "copy.n" = n ∧
        σ.vars "copy.row" = k * i.val + a.val ∧
        σ.vars "copy.good" = k * h.val + c.val ∧
        σ.vars "copy.k" = k)
      computeCellTag
      (fun σ τ =>
        τ.vars "copy.tag" = sourceTag i h ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      17 := by
  intro σ ⟨hsourceArray, hnreg, hrowReg,
    hgoodReg, hkReg⟩
  obtain ⟨υ, hrCoords, hsrcRow, hsrcGood,
    harrCoords, houtCoords⟩ :=
    (ExpandedOriginalCoordinatesRAM.decodeCoordinates_original_spec
      hk i h a c B hrowB hgoodB hkB)
      σ ⟨hrowReg, hgoodReg, hkReg⟩
  have hυn : υ.vars "copy.n" = n := by
    rw [hrCoords.frame_var "copy.n" (by decide)]
    exact hnreg
  have hυSourceArray : υ.arrs "source.tags" =
      sourceTagArrayWords sourceTag := by
    rw [harrCoords]
    exact hsourceArray
  obtain ⟨θ, hrRead, hsrcTag, harrRead, houtRead⟩ :=
    (ExpandedSourceTagReadRAM.readSourceTag_spec
      B sourceTag i h hnB hcountB htag hthreeB)
      υ ⟨hυSourceArray, hυn, hsrcRow, hsrcGood⟩
  have htagB : sourceTag i h < B := by
    have := htag i h
    omega
  have htagEval : (Expr.var "copy.srcTag").evalB B θ =
      some (sourceTag i h) := by
    simpa only [hsrcTag] using
      (evalB_var (B := B) (σ := θ) (x := "copy.srcTag")
        (by simpa only [hsrcTag] using htagB))
  let τ := θ.setVar "copy.tag" (sourceTag i h)
  have hrAssign : Run B
      (.assign "copy.tag" (.var "copy.srcTag"))
      θ τ 2 := by
    simpa [τ, Expr.size] using Run.assign htagEval
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · simpa [computeCellTag] using
      hrCoords.seq (hrRead.seq hrAssign)
  · simp [τ]
  · simpa [τ] using harrRead.trans harrCoords
  · simpa [τ] using houtRead.trans houtCoords

end ExpandedOriginalCellTagRAM
end FairDivision.FE.Hardness
