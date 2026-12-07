import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPSolver
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPPath
import Mathlib.Tactic

/-!
# Two exact LP calls for source-allocation recovery

The first exact LP completes source columns with the manuscript's
support, row-surplus, and expenditure bounds.  The second exact LP
corrects row masses within the manuscript's path-transfer distance
bound.  A matching is used only to prove both rational LPs feasible;
the answer map consists of the two parsed solver words.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceTwoLP

open FairDivision.Finite
open RationalPathMove
open RationalColumnFill
open SourceColumnLP
open SupportCorrectionLP

/-- A matched support graph makes the physical two-LP answer map
return a rational doubly stochastic supported allocation. -/
theorem solveTwoLP_of_matching {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ)
    (Y : Fin n → Fin n → ℚ)
    (f : Fin n → Fin n) (M : ℚ)
    (hYnonneg : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hSupport : SupportedOnRat
      (fun i g => q g = 0 ∨ 0 < u i g) Y)
    (hfInjective : Function.Injective f)
    (hfAllowed : ∀ g, q g = 0 ∨ 0 < u (f g) g)
    (hq0 : ∀ g, 0 ≤ q g)
    (hqM : ∀ g, q g ≤ M)
    (hM : 0 ≤ M) :
    ∃ F Z : Fin n → Fin n → ℚ,
      solveColumn? (sourceAllowedBool u q) Y q M = some F ∧
      solveCorrection?
        (sourceAllowedBool u q) F
        (correctionBudget F) = some Z ∧
      IsColumnStochasticRat F ∧
      IsColumnStochasticRat Z ∧
      (∀ i, rowMassRat Z i = 1) ∧
      SupportedOnRat
        (fun i g => q g = 0 ∨ 0 < u i g) Z ∧
      (∀ i g, Y i g ≤ F i g) ∧
      (∀ i, (∑ g : Fin n, q g * F i g) ≤
        (∑ g : Fin n, q g * Y i g) +
          M * selectedDeficit Y q) ∧
      (∑ i : Fin n, ∑ g : Fin n,
        |(Z i g : ℝ) - (F i g : ℝ)|) ≤
        (2 * n : ℝ) *
          (surplusBudget Y q : ℝ) := by
  classical
  obtain ⟨F, hcolumnWord, hF, hFsupport,
    hmono, hsurplus, hprice⟩ :=
    solveColumn_of_matching u q Y f M
      hYnonneg hcol hSupport hfAllowed
      hq0 hqM hM
  let allowed := sourceAllowedBool u q
  let e : Fin n ≃ Fin n :=
    Equiv.ofBijective f hfInjective.bijective_of_finite
  have he : ∀ g, allowed (e g) g = true := by
    intro g
    exact (sourceAllowedBool_iff u q (e g) g).2
      (hfAllowed g)
  have hFbool : SupportedOnRat
      (fun i g => allowed i g = true) F := by
    intro i g hentry
    exact (sourceAllowedBool_iff u q i g).2
      (hFsupport i g hentry)
  obtain ⟨Z, hcorrectionWord, hZ, hZrows,
    hZbool, hcost⟩ :=
    solveCorrection_of_matching allowed e he
      F hF hFbool
  have hZsupport : SupportedOnRat
      (fun i g => q g = 0 ∨ 0 < u i g) Z := by
    intro i g hentry
    exact (sourceAllowedBool_iff u q i g).1
      (hZbool i g hentry)
  have hsurplusReal :
      (∑ i : Fin n,
        rowSurplus (fun a g => (F a g : ℝ)) i) ≤
        (surplusBudget Y q : ℝ) := by
    have hr :
        ((∑ i : Fin n, rowSurplusRat F i : ℚ) : ℝ) ≤
          (surplusBudget Y q : ℝ) := by
      exact_mod_cast hsurplus
    simpa only [Rat.cast_sum,
      rowSurplusRat_cast] using hr
  have hnonneg : (0 : ℝ) ≤ 2 * n := by positivity
  refine ⟨F, Z, hcolumnWord, hcorrectionWord,
    hF, hZ, hZrows, hZsupport, hmono, hprice, ?_⟩
  exact hcost.trans
    (mul_le_mul_of_nonneg_left hsurplusReal hnonneg)

end SourceTwoLP
end FairDivision.FE.Hardness
