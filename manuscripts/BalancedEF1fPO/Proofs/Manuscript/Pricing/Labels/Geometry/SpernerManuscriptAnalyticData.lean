import BalancedEF1fPO.Proofs.Manuscript.Verification.Kuhn.SpernerLemmas.SpernerKuhnSelectedDualParameters
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteBoundaryItemSelector
/-! The original manuscript's numerical parameters and boundary inequalities, independent of the physical implementation of the price oracle. -/
set_option autoImplicit false
namespace FairDivision.FE.SpernerSlotScoreParameterRAM
/-- The squared-norm envelope in the manuscript's QP regularization. -/
def dualSquareBound (n m : ℕ) (V : ℚ) : ℚ :=
  ((n + m : ℕ) : ℚ) * (4 * V + 1) ^ 2

end FairDivision.FE.SpernerSlotScoreParameterRAM
namespace FairDivision.FE.SpernerActualManuscriptColoring
open FairDivision.FE FairDivision.Optimization SpernerSlotScoreParameterRAM
/-- Original valuation data, together with the positive finite gap budget.
All query parameters below are functions of this record, never of a vertex. -/
structure Instance where
  d : ℕ
  m : ℕ
  v : Fin (d + 1) → Fin m → ℚ
  V : ℚ
  D : ℕ
  enoughItems : d + 1 ≤ m
  V_nonneg : 0 ≤ V
  value_bound : ∀ i g, |v i g| ≤ V
  D_pos : 0 < D

def residualBound (a : Instance) : ℚ :=
  2 * (((a.m / (a.d + 1) : ℕ) : ℚ) + 2) * a.V

def bundleBound (a : Instance) : ℚ :=
  2 * (((a.m / (a.d + 1) : ℕ) : ℚ) + 1) * a.V

def rho (a : Instance) : ℚ :=
  membershipRho (a.d + 1) (residualBound a) (bundleBound a)

def delta (a : Instance) : ℚ := membershipDelta (a.d + 1) a.D (rho a)

def lam (a : Instance) : ℚ :=
  delta a / (2 * dualSquareBound (a.d + 1) a.m a.V)

def prefixBound (a : Instance) : ℚ :=
  rationalPricePrefixBound (a.d + 1) a.m (4 * a.V + 1)

def eps (a : Instance) : ℚ := delta a / (2 * prefixBound a)

theorem residualBound_nonneg (a : Instance) : 0 ≤ residualBound a := by
  unfold residualBound
  have h:=a.V_nonneg
  positivity

theorem bundleBound_nonneg (a : Instance) : 0 ≤ bundleBound a := by
  unfold bundleBound
  have h:=a.V_nonneg
  positivity

theorem rho_pos (a : Instance) : 0 < rho a :=
  membershipRho_pos _ _ _ (Nat.succ_pos a.d)
    (residualBound_nonneg a) (bundleBound_nonneg a)

theorem rho_upper (a : Instance) : ((a.d + 1 : ℕ) : ℚ) * rho a < 1 :=
  membershipRho_mul_lt_one _ _ _ (Nat.succ_pos a.d)
    (residualBound_nonneg a) (bundleBound_nonneg a)

theorem delta_pos (a : Instance) : 0 < delta a :=
  membershipDelta_pos _ _ _ (Nat.succ_pos a.d) a.D_pos (rho_pos a)

theorem dualSquareBound_pos (a : Instance) :
    0 < dualSquareBound (a.d + 1) a.m a.V := by
  have hV := a.V_nonneg
  unfold dualSquareBound
  positivity

theorem lam_pos (a : Instance) : 0 < lam a :=
  div_pos (delta_pos a) (mul_pos (by norm_num) (dualSquareBound_pos a))

theorem prefixBound_pos (a : Instance) : 0 < prefixBound a := by
  exact rationalPricePrefixBound_pos _ _ (Nat.succ_pos a.d) _
    (by have h := a.V_nonneg; linarith)

theorem eps_pos (a : Instance) : 0 < eps a :=
  div_pos (delta_pos a) (mul_pos (by norm_num) (prefixBound_pos a))

theorem prefix_slack_exact (a : Instance) : eps a * prefixBound a = delta a / 2 := by
  unfold eps
  field_simp [(prefixBound_pos a).ne']

theorem total_slack_exact (a : Instance) :
    lam a * dualSquareBound (a.d + 1) a.m a.V + eps a * prefixBound a =
      delta a := by
  exact membership_slack_split (delta a) _ _
    (dualSquareBound_pos a) (prefixBound_pos a)

/-- The exact boundary inequality, with no user-supplied margin field. -/
theorem boundary_margin (a : Instance) :
    ((a.d + 1 - 1 : ℕ) : ℝ) *
      ((eps a : ℝ) * pricePrefixBound (a.d + 1) a.m (4 * (a.V : ℝ) + 1) +
        (rho a : ℝ) *
          (2 * (((a.m / (a.d + 1) : ℕ) : ℝ) + 1) * (a.V : ℝ))) +
      4 * (delta a : ℝ) <
    (membershipGamma : ℝ) *
      (1 / (((a.d + 1 : ℕ) : ℝ)) - (rho a : ℝ)) -
      (rho a : ℝ) *
        (2 * (((a.m / (a.d + 1) : ℕ) : ℝ) + 2) * (a.V : ℝ)) := by
  have hC : pricePrefixBound (a.d + 1) a.m (4 * (a.V : ℝ) + 1) =
      (prefixBound a : ℝ) := by
    simpa [prefixBound] using
      pricePrefixBound_cast (a.d + 1) a.m (4 * a.V + 1)
  have hmargin := membershipLabel_item_margin_from_rational_data (n:=a.d+1) (m:=a.m)
    (Nat.succ_pos a.d) a.D_pos (4 * (a.V : ℝ) + 1)
    (residualBound a) (bundleBound a) a.V (prefixBound a) (eps a)
    (residualBound_nonneg a) (bundleBound_nonneg a)
    (by simpa [delta, rho] using (prefix_slack_exact a).le)
    (by simp [residualBound]) (by simp [bundleBound]) hC
  simpa only [rho, delta] using hmargin

end FairDivision.FE.SpernerActualManuscriptColoring
