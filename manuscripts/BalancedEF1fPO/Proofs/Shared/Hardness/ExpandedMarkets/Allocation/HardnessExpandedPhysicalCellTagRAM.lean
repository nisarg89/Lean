import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopyIndexRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedNamedCellTagRAM
import Mathlib.Tactic

/-!
# One physical copied-market category cell from represented source tags

The copied-item quotient is decoded once, then the fixed named-market
population branch writes the category. The result is exactly the
integer-only row-major category function used by both public writers.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedPhysicalCellTagRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Fixed physical copied-cell category command. -/
def computePhysicalTag : Com :=
  .seq ExpandedCopyIndexRAM.decodeGood
    ExpandedNamedCellTagRAM.computeCellTag

theorem computePhysicalTag_spec
    {n k T d Q : ℕ} (hT : 0 < T)
    (hk : 0 < k) (hQ : 0 < Q)
    (sourceTag : Fin n → Fin n → ℕ)
    (htag : ∀ i h, sourceTag i h ≤ 2)
    (i : Fin (expandedAgentCount n k T))
    (z : Fin (expandedAgentCount n k T * Q))
    (B : ℕ)
    (hAB : expandedAgentCount n k T < B)
    (hitemsB : expandedAgentCount n k T * Q < B)
    (hQB : Q < B)
    (hnB : n < B) (hkB : k < B)
    (hTB : T < B) (hcountB : n * n < B)
    (horiginalsB : n * k < B)
    (htwiceB : 2 * (n * k) < B)
    (hgoodLimitB :
      n * k + universalGoodCount n k d < B)
    (hinterpLenB : 2 * T - 1 < B)
    (hthreeB : 2 < B) :
    Spec B
      (fun σ =>
        σ.arrs "source.tags" =
          sourceTagArrayWords sourceTag ∧
        σ.vars "copy.n" = n ∧
        σ.vars "copy.k" = k ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.row" = i.val ∧
        σ.vars "copy.z" = z.val ∧
        σ.vars "copy.Q" = Q ∧
        σ.vars "copy.originals" = n * k ∧
        σ.vars "copy.twice" = 2 * (n * k) ∧
        σ.vars "copy.goodLimit" =
          n * k + universalGoodCount n k d ∧
        σ.vars "copy.interpLen" = 2 * T - 1)
      computePhysicalTag
      (fun σ τ =>
        τ.vars "copy.tag" =
          expandedNumericPhysicalCategory n k T d Q hT
            (sourceTagArrayWords sourceTag)
            i.val z.val ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      68 := by
  intro σ ⟨hsourceArray, hnreg, hkreg, hTreg,
    hrowReg, hzReg, hQreg, horiginalsReg,
    htwiceReg, hgoodLimitReg, hlenReg⟩
  let p := finProdFinEquiv.symm z
  let a := (expandedAgentCode n k T).symm i
  let g := (expandedGoodCode n k T d).symm p.1
  have hidx : z.val / Q = p.1.val := by
    have hz : z = finProdFinEquiv p := (finProdFinEquiv.apply_symm_apply z).symm
    rw [hz]
    exact expandedPhysicalCopy_div hQ p.1 p.2
  have hzB : z.val < B := z.isLt.trans hitemsB
  obtain ⟨υ, hrCopy, hgoodIndex,
    harrCopy, houtCopy⟩ :=
    (ExpandedCopyIndexRAM.decodeGood_spec
      B z.val Q hzB hQB)
      σ ⟨hzReg, hQreg⟩
  have hυSourceArray : υ.arrs "source.tags" =
      sourceTagArrayWords sourceTag := by
    rw [harrCopy]
    exact hsourceArray
  have hυn : υ.vars "copy.n" = n := by
    rw [hrCopy.frame_var "copy.n" (by decide)]
    exact hnreg
  have hυk : υ.vars "copy.k" = k := by
    rw [hrCopy.frame_var "copy.k" (by decide)]
    exact hkreg
  have hυT : υ.vars "copy.T" = T := by
    rw [hrCopy.frame_var "copy.T" (by decide)]
    exact hTreg
  have hυRow : υ.vars "copy.row" =
      ((expandedAgentCode n k T) a).val := by
    rw [hrCopy.frame_var "copy.row" (by decide)]
    simpa [a] using hrowReg
  have hυGood : υ.vars "copy.good" =
      ((expandedGoodCode n k T d) g).val := by
    simpa [g, hidx] using hgoodIndex
  have hυOriginals : υ.vars "copy.originals" =
      n * k := by
    rw [hrCopy.frame_var "copy.originals" (by decide)]
    exact horiginalsReg
  have hυTwice : υ.vars "copy.twice" =
      2 * (n * k) := by
    rw [hrCopy.frame_var "copy.twice" (by decide)]
    exact htwiceReg
  have hυGoodLimit : υ.vars "copy.goodLimit" =
      n * k + universalGoodCount n k d := by
    rw [hrCopy.frame_var "copy.goodLimit" (by decide)]
    exact hgoodLimitReg
  have hυLen : υ.vars "copy.interpLen" =
      2 * T - 1 := by
    rw [hrCopy.frame_var "copy.interpLen" (by decide)]
    exact hlenReg
  obtain ⟨τ, hrTag, hcategory,
    harrTag, houtTag⟩ :=
    (ExpandedNamedCellTagRAM.computeCellTag_named_spec
      hT hk sourceTag htag a g B hAB hnB hkB
      hTB hcountB horiginalsB htwiceB
      hgoodLimitB hinterpLenB hthreeB)
      υ ⟨hυSourceArray, hυn, hυk, hυT,
        hυRow, hυGood, hυOriginals, hυTwice,
        hυGoodLimit, hυLen⟩
  refine ⟨τ, ?_, ?_, harrTag.trans harrCopy,
    houtTag.trans houtCopy⟩
  · simpa [computePhysicalTag] using hrCopy.seq hrTag
  · rw [hcategory]
    exact (expandedNumericPhysicalCategory_named
      hT hk hQ sourceTag i z).symm

end ExpandedPhysicalCellTagRAM
end FairDivision.FE.Hardness
