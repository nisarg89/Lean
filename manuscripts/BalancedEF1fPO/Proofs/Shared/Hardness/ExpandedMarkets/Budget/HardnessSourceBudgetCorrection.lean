import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceColumnBudgetFill
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSupportedCorrection

/-!
# Source recovery with an expenditure bound

The final support-preserving row correction has L1 cost at most `2n`
times the completed matrix's row surplus. Bounded prices convert this
to the manuscript's additional expenditure cost. The statement keeps
the retained row surplus and positive-price column shortfall explicit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite

/-- Mathematical source completion with both the transportation L1
bound and the rowwise price bound. The costed rational computation is
separate. -/
theorem exists_sourceCompletion_withBudget {n : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (Y : Fin n → Fin n → ℝ)
    (f : Fin n → Fin n) (M : ℝ)
    (hYnonneg : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hSupport : SupportedOn
      (fun i g => q g = 0 ∨ 0 < u i g) Y)
    (hfInjective : Function.Injective f)
    (hfAllowed : ∀ g, q g = 0 ∨ 0 < u (f g) g)
    (hq0 : ∀ g, 0 ≤ q g) (hqM : ∀ g, q g ≤ M)
    (hM : 0 ≤ M) :
    ∃ Yfull Z : Fin n → Fin n → ℝ,
      IsColumnStochastic Yfull ∧
      SupportedOn (fun i g => q g = 0 ∨ 0 < u i g) Yfull ∧
      (∀ i g, Y i g ≤ Yfull i g) ∧
      IsColumnStochastic Z ∧
      SupportedOn (fun i g => q g = 0 ∨ 0 < u i g) Z ∧
      (∀ i, rowMass Z i = 1) ∧
      (∑ i : Fin n, ∑ g : Fin n, |Z i g - Yfull i g|) ≤
        2 * n * ((∑ i : Fin n, rowSurplus Y i) +
          ∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0),
            columnShortfall Y g) ∧
      (∀ i, (∑ g : Fin n, q g * Z i g) ≤
        (∑ g : Fin n, q g * Y i g) +
          M * (∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0),
            columnShortfall Y g) +
          M * (2 * n * ((∑ j : Fin n, rowSurplus Y j) +
            ∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0),
              columnShortfall Y g))) := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun g => q g ≠ 0)
  let D : ℝ := ∑ g ∈ S, columnShortfall Y g
  let R : ℝ := ∑ j : Fin n, rowSurplus Y j
  obtain ⟨Yfull, hYfull, hYfullSupport, hmono,
      hpriceYfull, hsurplus⟩ :=
    exists_sourceColumnFill_withBudget u q Y f M
      hYnonneg hcol hSupport hfAllowed hq0 hqM hM
  obtain ⟨Z, hZ, hZsupport, hrows, hL1⟩ :=
    exists_supportedSourceCorrection u q Yfull
      hYfull hYfullSupport f hfInjective hfAllowed
  have hL1final :
      (∑ i : Fin n, ∑ g : Fin n, |Z i g - Yfull i g|) ≤
        2 * n * (R + D) :=
    hL1.trans (mul_le_mul_of_nonneg_left hsurplus (by positivity))
  refine ⟨Yfull, Z, hYfull, hYfullSupport, hmono,
    hZ, hZsupport, hrows, hL1final, ?_⟩
  intro i
  have hpriceZ := weightedRow_le_add_totalL1 q Yfull Z M
    (2 * n * (R + D)) hq0 hqM hM hL1final i
  have hpriceY := hpriceYfull i
  linarith

end FairDivision.FE.Hardness
