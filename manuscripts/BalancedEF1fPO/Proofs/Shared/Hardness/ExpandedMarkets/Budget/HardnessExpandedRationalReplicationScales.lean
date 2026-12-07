import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessReplicationCountCore
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedRationalScales
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryBudgetAlgebra
import Mathlib.Tactic

/-!
# Effective replication counts for the fixed-gap FE reduction

The mathematical goods and chores transfer uses integers `E` and `D`
above `12/e` and `2/c`. For a fixed rational approximation target, the
paper's tolerances are rational constants, so rational ceiling gives
computable fixed replication counts.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Rational form of the paper's envy tolerance. -/
def expandedRationalEnvyTolerance (ζ : ℚ) : ℚ :=
  min (1 / 1200)
    (expandedRationalRho ζ /
      (1000 * (144 * (expandedRationalDimension ζ : ℚ)) *
        (expandedRationalInterpolation ζ : ℚ)))

/-- Rational form of the paper's robustness tolerance. -/
def expandedRationalRobustTolerance (ζ : ℚ) : ℚ :=
  min ((1 / 24 : ℚ) / 2)
    (expandedRationalRho ζ /
      (10000 * (144 * (expandedRationalDimension ζ : ℚ))))

/-- Fixed replication factor controlling copied fairness error. -/
def expandedRationalReplicationE (ζ : ℚ) : ℕ :=
  Nat.ceil (12 / expandedRationalEnvyTolerance ζ) + 1

/-- Fixed replication factor controlling Pareto robustness error. -/
def expandedRationalReplicationD (ζ : ℚ) : ℕ :=
  Nat.ceil (2 / expandedRationalRobustTolerance ζ) + 1

/-- Exact cast of the rational envy tolerance into the real recovery
parameter. -/
theorem expandedRationalEnvyTolerance_cast (ζ : ℚ) :
    (expandedRationalEnvyTolerance ζ : ℝ) =
      expandedRecoveryEnvyTolerance
        (144 * (expandedRationalDimension ζ : ℝ))
        (min ((ζ : ℝ) / 100) (1 / 100))
        (expandedRationalInterpolation ζ : ℝ) := by
  unfold expandedRationalEnvyTolerance
    expandedRecoveryEnvyTolerance expandedRationalRho
  simp only [Rat.cast_min, Rat.cast_div, Rat.cast_mul,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]

/-- Exact cast of the rational robustness tolerance into the real
recovery parameter. -/
theorem expandedRationalRobustTolerance_cast (ζ : ℚ) :
    (expandedRationalRobustTolerance ζ : ℝ) =
      expandedRecoveryRobustTolerance
        (144 * (expandedRationalDimension ζ : ℝ))
        (min ((ζ : ℝ) / 100) (1 / 100)) := by
  unfold expandedRationalRobustTolerance
    expandedRecoveryRobustTolerance expandedRationalRho
  simp only [Rat.cast_min, Rat.cast_div, Rat.cast_mul,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]

/-- Both replication factors meet the exact real inequalities used by
the copied goods and chores transfer. -/
theorem expandedRationalReplicationScales_spec
    {ζ : ℚ} (hζ : 0 < ζ) :
    let d := expandedRationalDimension ζ
    let T := expandedRationalInterpolation ζ
    let ρ : ℝ := min ((ζ : ℝ) / 100) (1 / 100)
    let M : ℝ := 144 * (d : ℝ)
    let e := expandedRecoveryEnvyTolerance M ρ T
    let c := expandedRecoveryRobustTolerance M ρ
    0 < expandedRationalReplicationE ζ ∧
      0 < expandedRationalReplicationD ζ ∧
      12 / e ≤ (expandedRationalReplicationE ζ : ℝ) ∧
      2 / c ≤ (expandedRationalReplicationD ζ : ℝ) := by
  let eQ := expandedRationalEnvyTolerance ζ
  let cQ := expandedRationalRobustTolerance ζ
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let ρ : ℝ := min ((ζ : ℝ) / 100) (1 / 100)
  let M : ℝ := 144 * (d : ℝ)
  let e := expandedRecoveryEnvyTolerance M ρ T
  let c := expandedRecoveryRobustTolerance M ρ
  have hscale := expandedRationalScales_real_spec hζ
  have hd : 0 < d := hscale.1
  have hT : 0 < T := hscale.2.1
  have hρ : 0 < ρ := hscale.2.2.1
  have hM : 0 < M := by
    dsimp [M]
    exact mul_pos (by norm_num) (Nat.cast_pos.mpr hd)
  have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have he : 0 < e := by
    dsimp [e, expandedRecoveryEnvyTolerance]
    exact lt_min (by norm_num) (div_pos hρ (by positivity))
  have hc : 0 < c := by
    dsimp [c, expandedRecoveryRobustTolerance]
    exact lt_min (by norm_num) (div_pos hρ (by positivity))
  have hEceil : 12 / eQ ≤
      (Nat.ceil (12 / eQ) : ℚ) := Nat.le_ceil _
  have hDceil : 2 / cQ ≤
      (Nat.ceil (2 / cQ) : ℚ) := Nat.le_ceil _
  have hErat : 12 / eQ ≤
      (expandedRationalReplicationE ζ : ℚ) := by
    change 12 / eQ ≤ ((Nat.ceil (12 / eQ) + 1 : ℕ) : ℚ)
    push_cast
    linarith [hEceil]
  have hDrat : 2 / cQ ≤
      (expandedRationalReplicationD ζ : ℚ) := by
    change 2 / cQ ≤ ((Nat.ceil (2 / cQ) + 1 : ℕ) : ℚ)
    push_cast
    linarith [hDceil]
  have hEreal : 12 / e ≤
      (expandedRationalReplicationE ζ : ℝ) := by
    have hcast := expandedRationalEnvyTolerance_cast ζ
    change (eQ : ℝ) = e at hcast
    rw [← hcast]
    exact_mod_cast hErat
  have hDreal : 2 / c ≤
      (expandedRationalReplicationD ζ : ℝ) := by
    have hcast := expandedRationalRobustTolerance_cast ζ
    change (cQ : ℝ) = c at hcast
    rw [← hcast]
    exact_mod_cast hDrat
  exact ⟨by dsimp [expandedRationalReplicationE]; omega,
    by dsimp [expandedRationalReplicationD]; omega,
    hEreal, hDreal⟩

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

/-- The agent count computed from the fixed rational target and the
source size. -/
abbrev expandedFixedAgentCount (ζ : ℚ) (n : ℕ) : ℕ :=
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let C := expandedRationalCopyCoefficient ζ
  let k := expandedPolynomialCopyCount d T C n
  expandedAgentCount n k T

/-- The number of physical copies of each good in the fixed market. -/
abbrev expandedFixedReplicationCount (ζ : ℚ) (n : ℕ) : ℕ :=
  let A := expandedFixedAgentCount ζ n
  let E := expandedRationalReplicationE ζ
  let D := expandedRationalReplicationD ζ
  replicationCount A E D

/-- A positive source size gives the constructed market an agent. -/
theorem expandedFixedAgentCount_pos
    (ζ : ℚ) {n : ℕ} (hn : 0 < n) :
    0 < expandedFixedAgentCount ζ n := by
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let C := expandedRationalCopyCoefficient ζ
  let k := expandedPolynomialCopyCount d T C n
  have hd : 0 < d := by
    dsimp [d, expandedRationalDimension]
    omega
  have hbody :
      0 < C * (n + 1) ^ 2 + 2 * T +
        interpolationCount n T + 2 := by omega
  have hk : 0 < k := by
    dsimp [k, expandedPolynomialCopyCount]
    exact Nat.mul_pos hd hbody
  have hcopy : 0 < 2 * k * n :=
    Nat.mul_pos (Nat.mul_pos (by omega : 0 < 2) hk) hn
  change 0 < 2 * k * n + interpolationCount n T
  exact lt_of_lt_of_le hcopy (Nat.le_add_right _ _)


end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness.ComputedFixedRecovery

open FairDivision.Finite

abbrev copies (ζ : ℚ) (n : ℕ) := expandedPolynomialCopyCount
  (expandedRationalDimension ζ) (expandedRationalInterpolation ζ)
  (expandedRationalCopyCoefficient ζ) n

theorem copies_pos (ζ : ℚ) (n : ℕ) : 0 < copies ζ n := by
  have hd : 0 < expandedRationalDimension ζ := by
    unfold expandedRationalDimension
    omega
  unfold copies expandedPolynomialCopyCount
  exact Nat.mul_pos hd (by omega)

theorem sourceValues_cast {n : ℕ} (u : Fin n → Fin n → ℚ)
    (h : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1) :
    ∀ i g, (u i g : ℝ) = 0 ∨ (u i g : ℝ) = 1 / 2 ∨ (u i g : ℝ) = 1 := by
  intro i g
  rcases h i g with h | h | h
  · exact Or.inl (by exact_mod_cast h)
  · refine Or.inr (Or.inl ?_)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      congrArg (fun q : ℚ => (q : ℝ)) h
  · exact Or.inr (Or.inr (by exact_mod_cast h))


end FairDivision.FE.Hardness.ComputedFixedRecovery
