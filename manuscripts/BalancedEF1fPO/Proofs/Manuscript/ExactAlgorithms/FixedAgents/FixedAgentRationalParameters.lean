import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentFewTiesRecovery

/-!
# Explicit rational perturbation parameters for the fixed-agent proof

The radius is a rational minimum of the manuscript's fairness margin and
the (weaker) Gram-denominator Pareto margin. Its numerator and denominator
are concrete arithmetic expressions in the input dimensions and value bound.
The bit-length estimate is a separate computational obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The uniform weight floor, represented in rational arithmetic. -/
def fixedAgentRhoQ (n m V : ℕ) : ℚ :=
  (1 / 4 : ℚ) /
    (4 * (n : ℚ) *
      ((1 / 4 : ℚ) + (2 * (n : ℚ) + 4) *
        ((n : ℚ) * (m : ℚ) * ((V : ℚ) + 1)) + 1))

/-- The utility-space Gram denominator in the integer proof. -/
def fixedAgentGramD (n m V : ℕ) : ℕ :=
  (n + 1).factorial *
    ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1) ^ (n + 1)

/-- An explicit rational perturbation radius strictly inside both bounds. -/
def fixedAgentEtaQ (n m V : ℕ) : ℚ :=
  min (1 / (16 * ((m : ℚ) + 1)))
    (fixedAgentRhoQ n m V /
      (8 * ((m : ℚ) + 1) * (fixedAgentGramD n m V : ℚ)))

/-- The rational floor is the real floor used by the KKM frame. -/
theorem fixedAgentRhoQ_cast (n m V : ℕ) :
    (fixedAgentRhoQ n m V : ℝ) =
      explicitRho n (1 / 4 : ℝ)
        ((n : ℝ) * (m : ℝ) * ((V : ℝ) + 1)) := by
  simp only [fixedAgentRhoQ, explicitRho]
  push_cast
  ring

/-- The explicit radius is positive. -/
theorem fixedAgentEtaQ_pos {n m V : ℕ} (hn : 0 < n) :
    0 < fixedAgentEtaQ n m V := by
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  unfold fixedAgentEtaQ fixedAgentRhoQ fixedAgentGramD
  apply lt_min
  · positivity
  · positivity

/-- The explicit radius is below one. -/
theorem fixedAgentEtaQ_le_one {n m V : ℕ} (hn : 0 < n) :
    (fixedAgentEtaQ n m V : ℝ) ≤ 1 := by
  have hq : fixedAgentEtaQ n m V ≤
      (1 / (16 * ((m : ℚ) + 1))) := min_le_left _ _
  have hR : (fixedAgentEtaQ n m V : ℝ) ≤
      1 / (16 * ((m : ℝ) + 1)) := by
    simpa using ((Rat.cast_le (K := ℝ)).2 hq)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hden : 0 < 16 * ((m : ℝ) + 1) := by positivity
  have hdiv : 1 / (16 * ((m : ℝ) + 1)) ≤ 1 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  exact hR.trans hdiv

/-- The radius leaves a strict margin below the next integer fairness
residual when the perturbed residual is at most one quarter. -/
theorem fixedAgentEtaQ_fair_margin {n m V : ℕ} (hn : 0 < n) :
    (1 / 4 : ℝ) + 2 * ((m : ℝ) + 1) *
      (fixedAgentEtaQ n m V : ℝ) < 1 := by
  have hq : fixedAgentEtaQ n m V ≤
      (1 / (16 * ((m : ℚ) + 1))) := min_le_left _ _
  have hR : (fixedAgentEtaQ n m V : ℝ) ≤
      1 / (16 * ((m : ℝ) + 1)) := by
    simpa using ((Rat.cast_le (K := ℝ)).2 hq)
  have hm : 0 < ((m : ℝ) + 1) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hR
    (show 0 ≤ 2 * ((m : ℝ) + 1) by positivity)
  have hfrac : 2 * ((m : ℝ) + 1) *
      (1 / (16 * ((m : ℝ) + 1))) = 1 / 8 := by
    field_simp
    ring
  rw [hfrac] at hscaled
  linarith

/-- The radius is below the positive-weight Pareto transfer threshold. -/
theorem fixedAgentEtaQ_pareto_margin {n m V : ℕ} (hn : 0 < n) :
    2 * (m : ℝ) * (fixedAgentEtaQ n m V : ℝ) <
      explicitRho n (1 / 4 : ℝ)
        ((n : ℝ) * (m : ℝ) * ((V : ℝ) + 1)) *
        (((1 / (((n + 1).factorial : ℚ) *
          ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1 : ℕ) ^
            (n + 1))) : ℚ) : ℝ) := by
  let D : ℕ := fixedAgentGramD n m V
  let rhoQ : ℚ := fixedAgentRhoQ n m V
  let etaQ : ℚ := fixedAgentEtaQ n m V
  have hD : 0 < D := by dsimp [D, fixedAgentGramD]; positivity
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  have hrho : (0 : ℚ) < rhoQ := by
    dsimp [rhoQ, fixedAgentRhoQ]
    have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
    positivity
  have hrhoR : (0 : ℝ) < rhoQ := by exact_mod_cast hrho
  have heta : (0 : ℝ) < etaQ := by
    exact_mod_cast fixedAgentEtaQ_pos (m := m) (V := V) hn
  have hq : etaQ ≤ rhoQ / (8 * ((m : ℚ) + 1) * (D : ℚ)) := by
    exact min_le_right _ _
  have hR : (etaQ : ℝ) ≤
      (rhoQ : ℝ) / (8 * ((m : ℝ) + 1) * (D : ℝ)) := by
    exact_mod_cast hq
  have hden : (0 : ℝ) < 8 * ((m : ℝ) + 1) * (D : ℝ) := by positivity
  have hscaled :
      (8 * ((m : ℝ) + 1) * (D : ℝ)) * (etaQ : ℝ) ≤ (rhoQ : ℝ) := by
    simpa only [mul_comm] using (le_div_iff₀ hden).mp hR
  have hless : 2 * (m : ℝ) * (D : ℝ) * (etaQ : ℝ) <
      (8 * ((m : ℝ) + 1) * (D : ℝ)) * (etaQ : ℝ) := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_pos hDreal heta]
  have htarget : 2 * (m : ℝ) * (etaQ : ℝ) <
      (rhoQ : ℝ) / (D : ℝ) := by
    apply (lt_div_iff₀ hDreal).2
    nlinarith [hless, hscaled]
  simpa [rhoQ, etaQ, D, fixedAgentRhoQ_cast,
    fixedAgentGramD, Rat.cast_div, Nat.cast_mul, Nat.cast_pow,
    div_eq_mul_inv, mul_inv_rev, mul_assoc] using htarget

end FairDivision.FE
