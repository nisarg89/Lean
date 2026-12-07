import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimTwoLowMass

/-!
# Claim 2 low-below-middle branch: mixed lower-link demand

For `q<m/2`, the lower-link low/middle dual is explicit. A positive
mass multiplier controls zero-value filler, and the budget/row-mass
identities bound middle payment by twice the low-price deficit. These
are the manuscript's second lower-comparison ingredients.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The lower link's low and middle options are simultaneously tight
for the mixed dual at `a=1/2`. -/
theorem hzLowerMixedDual_option_equalities
    (q m : ℝ) (hD : 0 < m - q) :
    let β := 1 / (2 * (m - q))
    let μ := (m - 2 * q) / (2 * (m - q))
    β * q + μ = 1 / 2 ∧ β * m + μ = 1 := by
  dsimp
  constructor <;> field_simp [ne_of_gt hD] <;> ring

/-- The price gap `Δ=m/2−q` is exactly the mixed dual's mass
multiplier times the price separation. -/
theorem hzLowerMixedDual_mass_gap_identity
    (q m : ℝ) (hD : 0 < m - q) :
    ((m - 2 * q) / (2 * (m - q))) * (m - q) = m / 2 - q := by
  field_simp [ne_of_gt hD] <;> ring

/-- The bounded price separation converts the approximate zero-value
mass charge into the paper's `O(ε/Δ)` estimate, in division-free form. -/
theorem hzLowerMixedZeroMass_gap_charge
    (ε Δ D μ Z : ℝ)
    (hΔ : 0 < Δ) (hD : 0 < D) (hDhi : D ≤ 3)
    (hμ : μ * D = Δ)
    (hZ : 0 ≤ Z) (hcharge : μ * Z ≤ 2 * ε) :
    Δ * Z ≤ 6 * ε := by
  have hμpos : 0 ≤ μ := by
    by_contra hn
    have hneg : μ < 0 := lt_of_not_ge hn
    have hprod := mul_neg_of_neg_of_pos hneg hD
    linarith
  have hμZ : 0 ≤ μ * Z := mul_nonneg hμpos hZ
  have hmul := mul_le_mul_of_nonneg_right hDhi hμZ
  nlinarith [hmul, hcharge, hμ]

/-- Exact row-mass and budget inequalities bound a lower link's
middle payment when `q<m/2`. This lemma makes no claim yet that the
zero-value mass is small; that is supplied by the mixed dual. -/
theorem hzLowerMiddlePayment_le_twiceDeficit
    (ε q m L M Z : ℝ)
    (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hgap : q ≤ m / 2)
    (hmass : L + M + Z = 1)
    (hbudget : q * L + m * M ≤ 1 + ε) :
    m * M ≤ 2 * (1 - q + ε + q * Z) := by
  have hD : m ≤ 2 * (m - q) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hD hM
  nlinarith [hmass, hbudget, hmul]

/-- Insert the Claim 1 low-price floor and the mixed-dual zero-mass
bound into the previous row inequality. The reciprocal `ε/Δ` is
represented by the positive-gap product `Δ·Z≤6ε`. -/
theorem hzLowerMiddlePayment_quantitative
    (ε q m L M Z δ Δ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hΔ : 0 < Δ)
    (hM : 0 ≤ M) (hZ : 0 ≤ Z)
    (hq : 0 ≤ q) (hqhi : q ≤ 11 / 10)
    (hqlower : 1 - δ - 59 * ε ≤ q)
    (hgap : q ≤ m / 2)
    (hmass : L + M + Z = 1)
    (hbudget : q * L + m * M ≤ 1 + ε)
    (hzero : Δ * Z ≤ 6 * ε) :
    Δ * (m * M) ≤
      2 * Δ * (δ + 60 * ε) + (66 / 5) * ε := by
  have hraw := hzLowerMiddlePayment_le_twiceDeficit
    ε q m L M Z hM hq hgap hmass hbudget
  have hqZ := mul_le_mul_of_nonneg_right hqhi hZ
  have hδbound : 1 - q + ε ≤ δ + 60 * ε := by linarith
  have hΔnonneg : 0 ≤ Δ := le_of_lt hΔ
  have hscaled := mul_le_mul_of_nonneg_left hraw hΔnonneg
  have hqZscaled := mul_le_mul_of_nonneg_left hqZ hΔnonneg
  have hzeroScaled := mul_le_mul_of_nonneg_left hzero (by norm_num : (0 : ℝ) ≤ 11 / 5)
  nlinarith [hscaled, hqZscaled, hzeroScaled, hδbound]

end FairDivision.FE.Hardness
