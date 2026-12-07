import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWirePopulationError
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireRowSums

/-!
# One actual two-group wire row differs from its ideal payment

The manuscript's Claim 3 estimate is derived from the restricted HZ row,
the exact mixed benchmark, and the explicit optimal demand dual.  The
head price cap and source low-price window are kept as Claim 1/2 inputs.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

theorem hzWireRow_actualIdealPaymentError {A : ℕ}
    (ε P q : ℝ) (hε : 0 ≤ ε)
    (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 5)
    (hq0 : 0 ≤ q) (hqhi : q ≤ 11 / 10) (hq1 : q < 1)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (i : Fin A) (L H : Finset (Fin A))
    (hdisj : Disjoint L H)
    (gL gH : Fin A) (hgL : gL ∈ L) (hgH : gH ∈ H)
    (hpL : ∀ g ∈ L, p g = q)
    (hpH : ∀ g ∈ H, p g = P)
    (hu : ∀ g, u i g =
      if g ∈ L then 1 / 2 else if g ∈ H then 1 else 0) :
    |(∑ g ∈ H, p g * x i g) -
      hzWireIdealPaymentPerBuyer P q| ≤ 25 * ε := by
  classical
  let S : Finset (Fin A) := Finset.univ \ (L ∪ H)
  let Lmass : ℝ := ∑ g ∈ L, x i g
  let Hmass : ℝ := ∑ g ∈ H, x i g
  let Z : ℝ := bundleMass x S i
  have hZ0 : 0 ≤ Z := by
    dsimp [Z, bundleMass]
    apply Finset.sum_nonneg
    intro g _
    exact hHZ.1.1 i g
  have hZzero : ∀ g ∈ S, u i g = 0 := by
    intro g hg
    have hg' : g ∉ L ∪ H := by
      simpa [S] using hg
    have hgL : g ∉ L := fun h => hg' (Finset.mem_union.mpr (Or.inl h))
    have hgH : g ∉ H := fun h => hg' (Finset.mem_union.mpr (Or.inr h))
    rw [hu g]
    simp [hgL, hgH]
  have hneq : gL ≠ gH := by
    intro h
    subst gH
    exact (Finset.disjoint_left.mp hdisj) hgL hgH
  have hrowDual : IsHZDemandDualOptimal (u i) p
      (hzWireBudgetMultiplier P q) (hzWireMassMultiplier P q) :=
    hzWireExplicitDemandDual (u i) p L H gL gH hgL hgH hdisj
      P q hPlo hq0 hqhi hq1 hHZ.2.1 hpL hpH hu
  have hμ : 1 / 4 ≤ hzWireMassMultiplier P q :=
    (hzWireExplicitDual_bounds P q hPlo hq0 hqhi).2.2
  have hZ : Z ≤ 8 * ε :=
    hzWireZeroValueMass_le_eightError ε hε u x p hHZ i
      (hzWireBudgetMultiplier P q) (hzWireMassMultiplier P q)
      hrowDual hμ S hZzero
  have hmass : Hmass + Lmass + Z = 1 := by
    have hsplit :
        (∑ g ∈ S, x i g) + (∑ g ∈ L ∪ H, x i g) = 1 := by
      have hdis : Disjoint S (L ∪ H) := Finset.sdiff_disjoint
      have hun : S ∪ (L ∪ H) = Finset.univ := by
        ext g
        simp [S]
      rw [← Finset.sum_union hdis, hun]
      exact hHZ.1.2.1 i
    rw [Finset.sum_union hdisj] at hsplit
    dsimp [Hmass, Lmass, Z, bundleMass]
    linarith
  have hpoint :=
    (noZeroValueExpenditure_iff_pointwise u x p hHZ.1.1 hHZ.2.1).mp
      hHZ.2.2.2.2.2
  have houtside (g : Fin A) (hgL : g ∉ L) (hgH : g ∉ H) :
      x i g * p g = 0 := by
    have hzero : u i g = 0 := by rw [hu g]; simp [hgL, hgH]
    calc
      x i g * p g = p g * x i g := mul_comm _ _
      _ = 0 := hpoint i g hzero
  have hspending : matchingSpending p x i = P * Hmass + q * Lmass := by
    simpa only [matchingSpending, Hmass, Lmass] using
      hzWireSpending_eq_twoGroupMasses (x i) p L H hdisj q P
        hpL hpH houtside
  have hbudget : P * Hmass + q * Lmass ≤ 1 + ε := by
    rw [← hspending]
    exact hHZ.2.2.2.1 i
  obtain ⟨t, _, hmix, y, hy, hyvalue⟩ :=
    hzWireLowCheap_budgetBenchmark (u i) p gL gH hneq
      q P hq0 hq1 hPlo (hpL gL hgL) (hpH gH hgH)
      (by rw [hu gL]; simp [hgL])
      (by
        have hnL : gH ∉ L :=
          fun h => (Finset.disjoint_left.mp hdisj) h hgH
        rw [hu gH]
        simp [hnL, hgH])
  have hvalue : crossValue u x i i = Hmass + Lmass / 2 := by
    have hs := hzWireValue_eq_twoGroupMasses
      (x i) (u i) L H hdisj hu
    change (∑ g : Fin A, x i g * u i g) = _
    rw [hs]
    dsimp [Hmass, Lmass]
    ring
  have hbest : (1 + t) / 2 ≤ Hmass + Lmass / 2 + ε := by
    have hh := hHZ.2.2.2.2.1 i y hy
    rw [hyvalue, hvalue] at hh
    exact hh
  have hraw := hzWireHighPayment_actual_le_twentyFiveError
    ε P q Hmass Lmass Z t hε hPlo hPhi hq0 hqhi
    hZ0 hZ hmass hbudget hmix hbest
  have hD : P - q ≠ 0 := by linarith
  have hideal := hzWireMixedPayment_eq_ideal P q t hD hmix
  have hpayment : (∑ g ∈ H, p g * x i g) = P * Hmass := by
    dsimp [Hmass]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [hpH g hg]
  rw [hpayment, ← hideal]
  exact hraw

end FairDivision.FE.Hardness
