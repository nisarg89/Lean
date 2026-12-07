import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireLowIdealError
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdWireActualError

/-!
# Actual outgoing low-wire payment in Claim 3

The two valued groups exhaust each wire buyer's expenditure by the
restricted zero-value rule.  The explicit dual makes total spending
near one, and the previously staged high-payment estimate gives the
low-payment error.  Claim 3 uses the outgoing low part of this identity.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- No-zero-value expenditure identifies a two-group buyer's total
spending with low plus high payment. -/
theorem hzWireRow_twoGroupPayment_eq_spending {A : ℕ}
    (ε : ℝ) (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (i : Fin A) (L H : Finset (Fin A))
    (hdisj : Disjoint L H) (q P : ℝ)
    (hpL : ∀ g ∈ L, p g = q)
    (hpH : ∀ g ∈ H, p g = P)
    (hu : ∀ g, u i g =
      if g ∈ L then 1 / 2 else if g ∈ H then 1 else 0) :
    matchingSpending p x i =
      (∑ g ∈ L, p g * x i g) +
      (∑ g ∈ H, p g * x i g) := by
  classical
  have hpoint :=
    (noZeroValueExpenditure_iff_pointwise u x p hHZ.1.1 hHZ.2.1).mp
      hHZ.2.2.2.2.2
  have houtside (g : Fin A) (hgL : g ∉ L) (hgH : g ∉ H) :
      x i g * p g = 0 := by
    have hzero : u i g = 0 := by rw [hu g]; simp [hgL, hgH]
    calc
      x i g * p g = p g * x i g := mul_comm _ _
      _ = 0 := hpoint i g hzero
  have hsplit := hzWireSpending_eq_twoGroupMasses
    (x i) p L H hdisj q P hpL hpH houtside
  have hL : (∑ g ∈ L, p g * x i g) = q * (∑ g ∈ L, x i g) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [hpL g hg]
  have hH : (∑ g ∈ H, p g * x i g) = P * (∑ g ∈ H, x i g) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [hpH g hg]
  rw [hL, hH]
  change (∑ g : Fin A, x i g * p g) = _
  exact hsplit.trans (add_comm _ _)

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Each numbered actual wire buyer's low-good expenditure differs from
`1−idealHigh` by at most `35ε`. -/
theorem wireBuyerFin_lowActualIdealPaymentError
    (hG : G.IsAdmissible)
    (u : Fin n) (v : G.outNeighbors u) (a : Fin s.wireMultiplicity)
    (ε P q : ℝ) (hε : 0 ≤ ε)
    (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 5)
    (hq0 : 0 ≤ q) (hqhi : q ≤ 11 / 10) (hq1 : q < 1)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (gL gH : Fin (s.marketSize G))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G u))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v.1))
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u), p g = q)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v.1), p g = P) :
    |(∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G u),
        p g * x
          ((s.buyerEquivFin G)
            (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G)) g) -
      (1 - hzWireIdealPaymentPerBuyer P q)| ≤ 35 * ε := by
  let i : Fin (s.marketSize G) := (s.buyerEquivFin G)
    (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G)
  let L := s.goodSetFin G hG (s.lowGoodSet G u)
  let H := s.goodSetFin G hG (s.highGoodSet G v.1)
  have hdisj : Disjoint L H := s.wireLowHigh_disjoint G hG u v
  have hu : ∀ g, s.marketValueFin G hG i g =
      if g ∈ L then 1 / 2 else if g ∈ H then 1 else 0 :=
    s.wireBuyer_marketValueFin_eq G hG u v a
  have hdual : IsHZDemandDualOptimal
      (s.marketValueFin G hG i) p
      (hzWireBudgetMultiplier P q) (hzWireMassMultiplier P q) :=
    hzWireExplicitDemandDual (s.marketValueFin G hG i) p
      L H gL gH hgL hgH hdisj P q hPlo hq0 hqhi hq1
      hHZ.2.1 hpriceL hpriceH hu
  have hspend := hzWireRow_spending_ge_one_sub_tenError
    ε P q hε hPlo hPhi hq0 hqhi
    (s.marketValueFin G hG) x p hHZ i hdual
  have hbudget := hHZ.2.2.2.1 i
  have hsum := hzWireRow_twoGroupPayment_eq_spending
    ε (s.marketValueFin G hG) x p hHZ i L H hdisj
    q P hpriceL hpriceH hu
  have hhigh := s.wireBuyerFin_actualIdealPaymentError G hG
    u v a ε P q hε hPlo hPhi hq0 hqhi hq1
    x p hHZ gL gH hgL hgH hpriceL hpriceH
  exact hzWireLowPayment_error_of_fullBudget ε
    (matchingSpending p x i)
    (∑ g ∈ L, p g * x i g)
    (∑ g ∈ H, p g * x i g)
    (hzWireIdealPaymentPerBuyer P q)
    hε hspend hbudget hsum hhigh

end ThresholdMarketScale
end FairDivision.FE.Hardness
