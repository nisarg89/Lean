import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedInterpolationCoordinatesRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagReadRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedInterpolationTagRAM
import Mathlib.Tactic

/-!
# One intermediate-agent/original-good FE category cell

The physical row is decoded into a source agent and interpolation
index; its original good is decoded into a source good. The represented
three-value source tag is read once and transformed by the manuscript's
two interpolation stages using fixed RAM branches.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedInterpolationCellTagRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Fixed intermediate-population cell category program. -/
def computeCellTag : Com :=
  .seq ExpandedInterpolationCoordinatesRAM.decodeCoordinates
    (.seq ExpandedSourceTagReadRAM.readSourceTag
      ExpandedInterpolationTagRAM.computeTag)

theorem computeCellTag_spec
    {n k T : ℕ} (hT : 0 < T) (hk : 0 < k)
    (sourceTag : Fin n → Fin n → ℕ)
    (htag : ∀ i h, sourceTag i h ≤ 2)
    (i h : Fin n) (t : Fin (2 * T - 1))
    (c : Fin k) (B : ℕ)
    (hrowB :
      2 * n * k + (2 * T - 1) * i.val + t.val < B)
    (hgoodB : k * h.val + c.val < B)
    (htwiceB : 2 * (n * k) < B)
    (hlenB : 2 * T - 1 < B)
    (hkB : k < B) (hnB : n < B)
    (hcountB : n * n < B)
    (hTB : T < B) (hthreeB : 2 < B) :
    Spec B
      (fun σ =>
        σ.arrs "source.tags" =
          sourceTagArrayWords sourceTag ∧
        σ.vars "copy.n" = n ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.row" =
          2 * n * k + (2 * T - 1) * i.val + t.val ∧
        σ.vars "copy.good" = k * h.val + c.val ∧
        σ.vars "copy.twice" = 2 * (n * k) ∧
        σ.vars "copy.interpLen" = 2 * T - 1 ∧
        σ.vars "copy.k" = k)
      computeCellTag
      (fun σ τ =>
        τ.vars "copy.tag" =
          expandedInterpolationNumericCategory T t
            (sourceTag i h) ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      45 := by
  intro σ ⟨hsourceArray, hnreg, hTreg,
    hrowReg, hgoodReg, htwiceReg, hlenReg, hkReg⟩
  obtain ⟨υ, hrCoords, hsrcRow, htReg,
    hsrcGood, harrCoords, houtCoords⟩ :=
    (ExpandedInterpolationCoordinatesRAM.decodeCoordinates_interpolation_spec
      hT hk i h t c B hrowB hgoodB htwiceB
      hlenB hkB)
      σ ⟨hrowReg, hgoodReg, htwiceReg, hlenReg,
        hkReg⟩
  have hυn : υ.vars "copy.n" = n := by
    rw [hrCoords.frame_var "copy.n" (by decide)]
    exact hnreg
  have hυT : υ.vars "copy.T" = T := by
    rw [hrCoords.frame_var "copy.T" (by decide)]
    exact hTreg
  have hυSourceArray : υ.arrs "source.tags" =
      sourceTagArrayWords sourceTag := by
    rw [harrCoords]
    exact hsourceArray
  obtain ⟨θ, hrRead, hsrcTag,
    harrRead, houtRead⟩ :=
    (ExpandedSourceTagReadRAM.readSourceTag_spec
      B sourceTag i h hnB hcountB htag hthreeB)
      υ ⟨hυSourceArray, hυn, hsrcRow, hsrcGood⟩
  have hθT : θ.vars "copy.T" = T := by
    rw [hrRead.frame_var "copy.T" (by decide)]
    exact hυT
  have hθt : θ.vars "copy.t" = t.val := by
    rw [hrRead.frame_var "copy.t" (by decide)]
    exact htReg
  have htagB : sourceTag i h < B := by
    have := htag i h
    omega
  have htNextB : t.val + 1 < B := by
    have ht := t.isLt
    omega
  obtain ⟨τ, hrTag, hcategory, harrTag, houtTag⟩ :=
    (ExpandedInterpolationTagRAM.computeTag_fin_spec
      B T t (sourceTag i h)
      hTB htNextB htagB hthreeB)
      θ ⟨hθT, hθt, hsrcTag⟩
  refine ⟨τ, ?_, hcategory, ?_, ?_⟩
  · simpa [computeCellTag] using
      hrCoords.seq (hrRead.seq hrTag)
  · exact harrTag.trans (harrRead.trans harrCoords)
  · exact houtTag.trans (houtRead.trans houtCoords)

end ExpandedInterpolationCellTagRAM
end FairDivision.FE.Hardness
