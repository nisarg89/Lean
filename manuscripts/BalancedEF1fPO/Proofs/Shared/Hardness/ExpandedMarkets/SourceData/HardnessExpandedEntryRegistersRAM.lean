import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedGoodsMagnitudeRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessIntegerEntryFieldsCore
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedChoresMagnitudeRAM
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRationalEntryWriterRAM
import Mathlib.Tactic

/-!
# Canonical rational field registers for an expanded copied-market entry

A physical market producer supplies the category and row index. The two
fixed programs below write the exact sign, numerator magnitude, and unit
denominator required by the public rational-entry writer. Goods and chores
share the same represented interface but use opposite signs.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedEntryRegistersRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Populate the three canonical fields of a copied goods value. -/
def setGoodsFields : Com :=
  .seq (setSignAndUnitDenominator 0)
    ExpandedGoodsMagnitudeRAM.computeMagnitude

theorem setGoodsFields_spec
    (B T tag r : ℕ)
    (hcap : 8 * T + 3 < B) (hT : 0 < T)
    (htag : tag ≤ 2) (hr : r ≤ 2 * T) :
    Spec B
      (fun σ =>
        σ.vars "copy.T" = T ∧
        σ.vars "copy.tag" = tag ∧
        σ.vars "copy.r" = r)
      setGoodsFields
      (fun σ τ =>
        τ.vars "rat.s" = 0 ∧
        τ.vars "rat.n" = expandedGoodsTagMagnitude T tag r ∧
        τ.vars "rat.d" = 1 ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      18 := by
  intro σ hσ
  obtain ⟨υ, hsetup, hs, hd, hTreg, htagReg, hrReg,
      harr, hout⟩ :=
    setSignAndUnitDenominator_spec B 0 (by omega)
      (by omega) σ trivial
  obtain ⟨τ, hmag, hn, harrMag, houtMag⟩ :=
    ExpandedGoodsMagnitudeRAM.computeMagnitude_spec
      B T tag r hcap hT htag hr υ
      ⟨hTreg.trans hσ.1, htagReg.trans hσ.2.1,
        hrReg.trans hσ.2.2⟩
  have hsτ : τ.vars "rat.s" = 0 := by
    rw [hmag.frame_var "rat.s" (by decide)]
    exact hs
  have hdτ : τ.vars "rat.d" = 1 := by
    rw [hmag.frame_var "rat.d" (by decide)]
    exact hd
  refine ⟨τ, ?_, hsτ, hn, hdτ, ?_, ?_⟩
  · simpa [setGoodsFields] using (hsetup.seq hmag)
  · exact harrMag.trans harr
  · exact houtMag.trans hout

/-- Populate the three canonical fields of a copied negative chore
utility; the positive numerator magnitude is its cost. -/
def setChoresFields : Com :=
  .seq (setSignAndUnitDenominator 1)
    ExpandedChoresMagnitudeRAM.computeMagnitude

theorem setChoresFields_spec
    (B T tag r : ℕ)
    (hcap : 8 * T + 3 < B) (hT : 0 < T)
    (htag : tag ≤ 2) (hr : r ≤ 2 * T) :
    Spec B
      (fun σ =>
        σ.vars "copy.T" = T ∧
        σ.vars "copy.tag" = tag ∧
        σ.vars "copy.r" = r)
      setChoresFields
      (fun σ τ =>
        τ.vars "rat.s" = 1 ∧
        τ.vars "rat.n" = expandedChoresTagMagnitude T tag r ∧
        τ.vars "rat.d" = 1 ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      18 := by
  intro σ hσ
  obtain ⟨υ, hsetup, hs, hd, hTreg, htagReg, hrReg,
      harr, hout⟩ :=
    setSignAndUnitDenominator_spec B 1 (by omega)
      (by omega) σ trivial
  obtain ⟨τ, hmag, hn, harrMag, houtMag⟩ :=
    ExpandedChoresMagnitudeRAM.computeMagnitude_spec
      B T tag r hcap hT htag hr υ
      ⟨hTreg.trans hσ.1, htagReg.trans hσ.2.1,
        hrReg.trans hσ.2.2⟩
  have hsτ : τ.vars "rat.s" = 1 := by
    rw [hmag.frame_var "rat.s" (by decide)]
    exact hs
  have hdτ : τ.vars "rat.d" = 1 := by
    rw [hmag.frame_var "rat.d" (by decide)]
    exact hd
  refine ⟨τ, ?_, hsτ, hn, hdτ, ?_, ?_⟩
  · simpa [setChoresFields] using (hsetup.seq hmag)
  · exact harrMag.trans harr
  · exact houtMag.trans hout

end ExpandedEntryRegistersRAM
end FairDivision.FE.Hardness
