import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteBoundaryFlow
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FiniteBoundaryL1Margin
import Mathlib.Data.List.MinMax

/-!
# A fixed finite-slack witness has a support-respecting label

This module isolates the deterministic finite argmin from the manuscript's
label query. The list order resolves ties by agent index. The selected
allocation and prices remain inputs here; constructing them by exact
rational QP and maximum-cost flow is a separate algorithmic obligation.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Shifted divergence for one fixed balanced allocation. -/
noncomputable def finiteShiftedDivergence {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (ρ γ δ : ℝ) (w : stdSimplex ℝ (Fin n))
    (A : BalancedAllocation n m) (i : Fin n) : ℝ :=
  orderedFlowDivergence
    (shiftedFairnessFlow (simplexWeights ρ w)
      (fun X i j => fairnessResidual hn hmn v X i j) γ δ)
    A i

/-- Select the first agent of minimum shifted divergence. The list is
nonempty because there is at least one agent. -/
noncomputable def finiteShiftedLabel {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (ρ γ δ : ℝ) (w : stdSimplex ℝ (Fin n))
    (A : BalancedAllocation n m) : Fin n := by
  classical
  let d := finiteShiftedDivergence hn hmn v ρ γ δ w A
  let o := List.argmin d (List.finRange n)
  have ho : o.isSome :=
    Option.ne_none_iff_isSome.mp fun hnone =>
      (Nat.ne_of_gt hn)
        (List.finRange_eq_nil_iff.mp
          (List.argmin_eq_none.mp hnone))
  exact Option.get o ho

/-- The concrete first-hit selection has minimum divergence. -/
theorem finiteShiftedLabel_min {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (ρ γ δ : ℝ) (w : stdSimplex ℝ (Fin n))
    (A : BalancedAllocation n m) (k : Fin n) :
    finiteShiftedDivergence hn hmn v ρ γ δ w A
        (finiteShiftedLabel hn hmn v ρ γ δ w A) ≤
      finiteShiftedDivergence hn hmn v ρ γ δ w A k := by
  classical
  unfold finiteShiftedLabel
  dsimp only
  exact List.le_of_mem_argmin
    (List.mem_finRange k) (Option.get_mem _)

/-- Under the already proved analytic margin, the chosen label lies in
the simplex support. -/
theorem finiteShiftedLabel_support {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (ρ γ ε δ : ℝ)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hρUpper : (n : ℝ) * ρ < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n))
    (p : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ g, |p g| ≤ M)
    (hscore : IsScoreMax v (simplexWeights ρ w) p ε A.1)
    (hmargin :
      (n : ℝ) * (ε * pricePrefixBound n m M +
        2 * ρ * valueL1Bound v) + 4 * δ <
      γ * (1 / (n : ℝ) - ρ) - 4 * ρ * valueL1Bound v) :
    w.1 (finiteShiftedLabel hn hmn v ρ γ δ w A) ≠ 0 := by
  exact minimum_shifted_divergence_has_support
    hn hmn v ρ γ ε δ hρ hγ hρUpper hε hδ
    A w p M hM hp hscore hmargin
    (finiteShiftedLabel hn hmn v ρ γ δ w A)
    (finiteShiftedLabel_min hn hmn v ρ γ δ w A)

/-- The manuscript's rational `H,K,ρ,δ` choices supply exactly the
real-valued margin consumed by `finiteShiftedLabel_support`, once the
instance's L1 and price-prefix bounds are identified. -/
theorem membershipLabel_margin_from_rational_data {n m D : ℕ}
    (hn : 0 < n) (hD : 0 < D)
    (v : Fin n → Fin m → ℝ) (M : ℝ)
    (H K V CΦ ε : ℚ)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hV : 0 ≤ V) (hCΦ : 0 ≤ CΦ) (hε : 0 ≤ ε)
    (hdom : membershipGamma + (2 * (n : ℚ) + 4) * V ≤
      membershipGamma + H + ((n - 1 : ℕ) : ℚ) * K)
    (hprefix : ε * CΦ ≤
      membershipDelta n D (membershipRho n H K) / 2)
    (hVcast : valueL1Bound v = (V : ℝ))
    (hCcast : pricePrefixBound n m M = (CΦ : ℝ)) :
    (n : ℝ) * ((ε : ℝ) * pricePrefixBound n m M +
      2 * (membershipRho n H K : ℝ) * valueL1Bound v) +
      4 * (membershipDelta n D (membershipRho n H K) : ℝ) <
    (membershipGamma : ℝ) *
      (1 / (n : ℝ) - (membershipRho n H K : ℝ)) -
      4 * (membershipRho n H K : ℝ) * valueL1Bound v := by
  have hq := membership_L1_shifted_boundary_margin
    n D H K V CΦ ε hn hD hH hK hV hCΦ hε hdom hprefix
  rw [hVcast, hCcast]
  simpa using ((Rat.cast_lt (K := ℝ)).2 hq)

end FairDivision.FE
