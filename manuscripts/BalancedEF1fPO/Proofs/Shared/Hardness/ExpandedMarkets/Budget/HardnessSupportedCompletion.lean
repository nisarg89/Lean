import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSupportedCorrection
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessZeroPriceColumnFill
import FairDivision.Finite.ExactFairness.SupportedTransportationSelectedFill

/-!
# Source-column completion followed by supported row correction

First fill positive-price source columns into their matched allowed
owners. Fill remaining zero-price columns into row shortfalls. Finally
apply the quantitative supported row correction. The total row surplus
before the last step is bounded by the retained projection's surplus
plus the positive-price column deficit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite

/-- The three mathematical completion stages of Section 4, with the
exact quantity later bounded by `(I+B)/k`. This theorem does not
assert a polynomial-time implementation. -/
theorem exists_supportedSourceCompletion {n : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (Y : Fin n → Fin n → ℝ)
    (hYnonneg : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hSupport : SupportedOn
      (fun i g => q g = 0 ∨ 0 < u i g) Y)
    (f : Fin n → Fin n) (hfInjective : Function.Injective f)
    (hfAllowed : ∀ g, q g = 0 ∨ 0 < u (f g) g) :
    ∃ Yfull Z : Fin n → Fin n → ℝ,
      IsColumnStochastic Yfull ∧
      SupportedOn (fun i g => q g = 0 ∨ 0 < u i g) Yfull ∧
      (∀ i g, Y i g ≤ Yfull i g) ∧
      (∑ i : Fin n, rowSurplus Yfull i) ≤
        (∑ i : Fin n, rowSurplus Y i) +
          (∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0),
            columnShortfall Y g) ∧
      IsColumnStochastic Z ∧
      SupportedOn (fun i g => q g = 0 ∨ 0 < u i g) Z ∧
      (∀ i, rowMass Z i = 1) ∧
      (∑ i : Fin n, ∑ g : Fin n, |Z i g - Yfull i g|) ≤
        2 * n * ((∑ i : Fin n, rowSurplus Y i) +
          ∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0),
            columnShortfall Y g) := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun g => q g ≠ 0)
  have howner : ∀ g ∈ S,
      (q g = 0 ∨ 0 < u (f g) g) := by
    intro g _
    exact hfAllowed g
  obtain ⟨Y₁, hY₁nonneg, hY₁support, hY₁col,
      hY₁selected, _hY₁fixed, hY₁mono, hY₁surplus,
      _hY₁l1⟩ :=
    exists_selectedColumnFill
      (fun i g => q g = 0 ∨ 0 < u i g)
      Y S f hYnonneg hcol hSupport howner
  have hpaidFull : ∀ g, q g ≠ 0 →
      (∑ i : Fin n, Y₁ i g) = 1 := by
    intro g hq
    exact hY₁selected g (by simp [S, hq])
  obtain ⟨Yfull, hYfull, hYfullSupport, hYfullSurplus,
      hYfullMono, _hYfullPaid, _hYfullExpense,
      _hYfullL1⟩ :=
    exists_zeroPriceColumnFill u q Y₁ hY₁nonneg
      hY₁col hY₁support hpaidFull
  obtain ⟨Z, hZ, hZsupport, hZrows, hZl1⟩ :=
    exists_supportedSourceCorrection u q Yfull
      hYfull hYfullSupport f hfInjective hfAllowed
  have hsurplus :
      (∑ i : Fin n, rowSurplus Yfull i) ≤
      (∑ i : Fin n, rowSurplus Y i) +
        ∑ g ∈ S, columnShortfall Y g := by
    calc
      _ ≤ ∑ i : Fin n, rowSurplus Y₁ i := by
        apply Finset.sum_le_sum
        intro i _
        exact hYfullSurplus i
      _ ≤ _ := hY₁surplus
  refine ⟨Yfull, Z, hYfull, hYfullSupport, ?_,
    hsurplus, hZ, hZsupport, hZrows, ?_⟩
  · intro i g
    exact (hY₁mono i g).trans (hYfullMono i g)
  · exact hZl1.trans
      (mul_le_mul_of_nonneg_left hsurplus (by positivity))

end FairDivision.FE.Hardness
