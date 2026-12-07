import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalReplicationScales
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedComputedDualData
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalRawDualWorker
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalRobustTwoLPWorker
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedMaximumSpendingRAM
import Mathlib.Tactic

/-!
# Deterministic source recovery from actual rational solver replies

This answer function uses the literal common-gain reply, the minimal
supporting-price scan, the calculated maximum expenditure, the exact
source projection, and the two literal recovery-LP replies. The shared
manuscript workers prove correctness for these particular computed
values; no independently chosen dual or recovered allocation is used.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open RationalCommonLP SourceColumnLP SupportCorrectionLP
open Lax109476.RationalCertificates Lax109476.RationalEncoding
open FairDivision.Optimization.LaxCertificateDecoder

/-- The three-call rational answer map used by the physical implementation. -/
noncomputable def computedSourceRecovery? {n k T d : ℕ}
    (hA : 0 < expandedAgentCount n k T) (hk : 0 < k)
    (u : Fin n → Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (ρ : ℚ) : Option ((Fin n → ℚ) × (Fin n → Fin n → ℚ)) := do
  let w := expandedSquareValueRatExplicit (k := k) (T := T) (d := d) u
  let dual ← actualCommonDual? w x
  let p := minimalPriceRat hA w (weight dual) (potential dual)
  let b := MaximumSpendingRAM.maximumSpendingRat p x
  let q := expandedSourceCutoffPriceRat (d := d) (normalizedPriceRat p b) ρ ⟨0, hk⟩
  let Y := expandedRetainedSourceMassRat (d := d) u q x
  let F ← solveColumn? (sourceAllowedBool u q) Y q (144 * d : ℚ)
  let Z ← solveCorrection? (sourceAllowedBool u q) F (correctionBudget F)
  pure (q, Z)

/-- The manuscript's robust-allocation hypotheses guarantee that this
particular executable answer map returns a restricted approximate HZ solution. -/
theorem computedSourceRecovery_correct
    {n k T d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hd : 0 < d)
    (hA : 0 < expandedAgentCount n k T)
    (hdiv : d ∣ k) (hT : 0 < T) (hTtwo : 2 * T ≤ k)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      (u i g : ℝ) = 0 ∨
      (u i g : ℝ) = 1 / 2 ∨
      (u i g : ℝ) = 1)
    (hclasses : SourceClassCovered
      (fun i g => (u i g : ℝ)))
    (hzeroSource : ∃ g : Fin n, ∀ i, u i g = 0)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ)
    (hx : IsMatchingFractional
      (fun a g => (x a g : ℝ)))
    (e c : ℝ) (ρ : ℚ) (ζ : ℝ)
    (hEF : AdditiveEF e
      (expandedSquareValueExplicit (d := d)
        (fun i g => (u i g : ℝ)))
      (fun a g => (x a g : ℝ)))
    (he0 : 0 ≤ e) (hesmall : e ≤ 1 / 1200)
    (hc0 : 0 ≤ c)
    (hcsmall : c ≤ (1 / 24 : ℝ) / 2)
    (hθsmall : 1 / (d : ℝ) ≤ 1 / 1200)
    (hrobust :
      commonGainSup
        (expandedSquareValueExplicit (d := d)
          (fun i g => (u i g : ℝ)))
        (fun a g => (x a g : ℝ)) ≤
          c / (expandedAgentCount n k T : ℝ))
    (hρ : 0 < ρ)
    (hρsmall : (ρ : ℝ) ≤ 1 / 100)
    (hσsmall : (144 * (d : ℝ) * c) ≤
      (ρ : ℝ) / 10000)
    (hζ : 0 < ζ)
    (hρζ : (ρ : ℝ) ≤ ζ / 100)
    (hθζ : 1 / (d : ℝ) ≤ ζ / 100)
    (heζ : e ≤ ζ / 100)
    (hbudget :
      2 * (144 * (d : ℝ)) *
        (2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e) +
        8 * (144 * (d : ℝ) * c) ≤ (ρ : ℝ))
    (hcopyGap : interpolationCount n T + 1 < k)
    (hcopyBudget :
      100 * (144 * (d : ℝ)) *
        (2 * (n : ℝ) + 1) *
        ((interpolationCount n T : ℝ) + 1) ≤
          ζ * (k : ℝ)) :
    ∃ q : Fin n → ℚ, ∃ Z : Fin n → Fin n → ℚ,
      computedSourceRecovery? (d := d) hA hk u x ρ = some (q, Z) ∧
      IsRestrictedApproxHZ ζ (fun i g => (u i g : ℝ))
        (fun i g => (Z i g : ℝ)) (fun g => (q g : ℝ)) := by
  let w := expandedSquareValueRatExplicit (k := k) (T := T) (d := d) u
  obtain ⟨primal, dual, hRead, _⟩ :=
    RationalCommonLP.read_commonLP_optimal hA w x
      (expandedRationalUnitBounds (k := k) (T := T) (d := d) u hsource) hx
  let α := weight dual
  let ξ := potential dual
  let p := minimalPriceRat hA w α ξ
  let s := slackRat w x α ξ p
  obtain ⟨hα0, hαsum, hξ0, hp0, hSupport, hs0, hSum,
    hIdentical, hZero, hPrice⟩ :=
    computedExpandedDual_of_actual_reply hA u hsource x hx primal dual hRead
  obtain ⟨b, j, imax, hα₀, hαsum₀, hξ₀, hp₀, hSupport₀,
    hs₀, hSumBound, hIdentical₀, hZero₀, hPrice₀,
    hb, hUpper, hAt, hαmax, hRecip, hWeightSpending⟩ :=
    expandedRationalRawDual_of_givenCommonDual
      hn hk hd hdiv hTtwo u hsource hclasses x hx e c hEF he0 hesmall hθsmall hcsmall hrobust
      α ξ p s hα0 hαsum hξ0 hp0 hSupport hs0 hSum hIdentical hZero hPrice
  have hExact : MaximumSpendingRAM.maximumSpendingRat p x = b :=
    MaximumSpendingRAM.maximumSpendingRat_eq_of_maximizer p x b j hb.le hUpper hAt
  obtain ⟨F, Z, hColumn, hCorrection, hHZ⟩ :=
    restrictedHZ_of_expandedRationalGivenRawDual
      hn hk hd hdiv hT hTtwo u hsource hclasses hzeroSource x hx e c ρ ζ
      hEF he0 hesmall hc0 hcsmall hθsmall hrobust hρ hρsmall hσsmall
      hζ hρζ hθζ heζ hbudget hcopyGap hcopyBudget
      α ξ p s b j imax hα0 hαsum hξ0 hp0 hSupport hs0 hSumBound
      hIdentical hZero hPrice hb hUpper hAt hαmax hRecip hWeightSpending
  let q := expandedSourceCutoffPriceRat (d := d) (normalizedPriceRat p b) ρ ⟨0, hk⟩
  have hDual : actualCommonDual? w x = some dual := by
    simp [actualCommonDual?, hRead]
  have hAnswer : computedSourceRecovery? (d := d) hA hk u x ρ = some (q, Z) := by
    have hDual' : actualCommonDual? (expandedSquareValueRatExplicit (k := k) (T := T) (d := d) u) x =
        some dual := hDual
    simp only [computedSourceRecovery?, hDual']
    change (do
      let F ← solveColumn? (sourceAllowedBool u
        (expandedSourceCutoffPriceRat (d := d)
          (normalizedPriceRat p (MaximumSpendingRAM.maximumSpendingRat p x)) ρ ⟨0, hk⟩))
        (expandedRetainedSourceMassRat (d := d) u
          (expandedSourceCutoffPriceRat (d := d)
            (normalizedPriceRat p (MaximumSpendingRAM.maximumSpendingRat p x)) ρ ⟨0, hk⟩) x)
        (expandedSourceCutoffPriceRat (d := d)
          (normalizedPriceRat p (MaximumSpendingRAM.maximumSpendingRat p x)) ρ ⟨0, hk⟩)
        (144 * d : ℚ)
      let Z ← solveCorrection? (sourceAllowedBool u
        (expandedSourceCutoffPriceRat (d := d)
          (normalizedPriceRat p (MaximumSpendingRAM.maximumSpendingRat p x)) ρ ⟨0, hk⟩))
        F (correctionBudget F)
      pure (expandedSourceCutoffPriceRat (d := d)
        (normalizedPriceRat p (MaximumSpendingRAM.maximumSpendingRat p x)) ρ ⟨0, hk⟩, Z)) =
          some (q, Z)
    rw [hExact]
    simp only [hColumn]
    change (solveCorrection? (sourceAllowedBool u q) F (correctionBudget F)).bind
      (fun Z' => some (q, Z')) = some (q, Z)
    have hCorrection' : solveCorrection? (sourceAllowedBool u q) F (correctionBudget F) = some Z :=
      hCorrection
    rw [hCorrection']
    rfl
  exact ⟨q, Z, hAnswer, hHZ⟩

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness.ComputedFixedRecovery

open FairDivision.Finite

noncomputable def recover? (ζ : ℚ) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ)
    (x : Fin (expandedFixedAgentCount ζ n) → Fin (expandedFixedAgentCount ζ n) → ℚ) :=
  computedSourceRecovery? (d := expandedRationalDimension ζ)
    (expandedFixedAgentCount_pos ζ hn) (copies_pos ζ n) u x (expandedRationalRho ζ)

/-- Explicit fixed-scale numerical bounds suffice for the actual
computed common dual and the two actual recovery replies. -/
theorem robust_correct {ζ : ℚ} (hζ : 0 < ζ) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hclasses : SourceClassCovered (fun i g => (u i g : ℝ)))
    (hzeroSource : ∃ g : Fin n, ∀ i, (u i g : ℝ) = 0)
    (x : Fin (expandedFixedAgentCount ζ n) → Fin (expandedFixedAgentCount ζ n) → ℚ)
    (hrobust : IsPolynomialExpandedRobustAllocation
      (expandedRationalDimension ζ) (expandedRationalInterpolation ζ)
      (expandedRationalCopyCoefficient ζ) n (fun i g => (u i g : ℝ)) (ζ : ℝ)
      (fun i g => (x i g : ℝ))) :
    ∃ q : Fin n → ℚ, ∃ Z : Fin n → Fin n → ℚ,
      recover? ζ hn u x = some (q, Z) ∧
      IsRestrictedApproxHZ (ζ : ℝ) (fun i g => (u i g : ℝ))
        (fun i g => (Z i g : ℝ)) (fun g => (q g : ℝ)) := by
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let C := expandedRationalCopyCoefficient ζ
  let k := expandedPolynomialCopyCount d T C n
  let ρ : ℝ := min ((ζ : ℝ) / 100) (1 / 100)
  let M : ℝ := 144 * (d : ℝ)
  let e : ℝ := expandedRecoveryEnvyTolerance M ρ T
  let c : ℝ := expandedRecoveryRobustTolerance M ρ
  have hscales := expandedRationalScales_real_spec hζ
  change 0 < d ∧ 0 < T ∧ 0 < ρ ∧ ρ ≤ 1 / 100 ∧
    ρ ≤ (ζ : ℝ) / 100 ∧ 1 / (d : ℝ) ≤ 1 / 1200 ∧
    1 / (d : ℝ) ≤ (ζ : ℝ) / 100 ∧ 100 * M / ρ ≤ (T : ℝ) ∧
    200 * M * (2 * (T : ℝ) + 1) ≤ (ζ : ℝ) * (d : ℝ) * (C : ℝ) at hscales
  obtain ⟨hd, hT, hρ, hρsmall, hρζ, hθsmall, hθζ, hTlarge, hC⟩ := hscales
  have hζreal : (0 : ℝ) < ζ := by exact_mod_cast hζ
  have hdreal : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hM : 1 ≤ M := by
    have hdone : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [M]
    nlinarith
  have hTone : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have heζ : e ≤ (ζ : ℝ) / 100 :=
    expandedRecoveryEnvyTolerance_le_target hM hρ hTone hρζ
  have hnumbudget := expandedRecovery_minChoices_budget
    (M := M) (ρ := ρ) (T := T) hM hρ hT hTlarge
  change 0 ≤ e ∧ e ≤ 1 / 1200 ∧ 0 ≤ c ∧ c ≤ (1 / 24 : ℝ) / 2 ∧
    M * c ≤ ρ / 10000 ∧
    2 * M * (2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e) + 8 * (M * c) ≤ ρ at hnumbudget
  obtain ⟨he0, hesmall, hc0, hcsmall, hσsmall, hbudget⟩ := hnumbudget
  have hcopy := expandedPolynomialCopyCount_spec
    n d T C hd M (ζ : ℝ) (by linarith : 0 ≤ M) hζreal hC
  change 0 < k ∧ d ∣ k ∧ 2 * T ≤ k ∧ interpolationCount n T + 1 < k ∧
    100 * M * (2 * (n : ℝ) + 1) * ((interpolationCount n T : ℝ) + 1) ≤
      (ζ : ℝ) * (k : ℝ) at hcopy
  obtain ⟨hk, hdiv, hTtwo, hgap, hcopyBudget⟩ := hcopy
  change IsMatchingFractional (fun i g => (x i g : ℝ)) ∧
    AdditiveEF e (expandedSquareValueExplicit (d := d) (fun i g => (u i g : ℝ)))
      (fun i g => (x i g : ℝ)) ∧
    commonGainSup (expandedSquareValueExplicit (d := d) (fun i g => (u i g : ℝ)))
      (fun i g => (x i g : ℝ)) ≤ c / (expandedAgentCount n k T : ℝ) at hrobust
  obtain ⟨hx, hEF, hgain⟩ := hrobust
  have hρcast : (expandedRationalRho ζ : ℝ) = ρ := by
    dsimp [expandedRationalRho, ρ]
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_min (K := ℝ) (ζ / 100) (1 / 100))
  have hρrat : 0 < expandedRationalRho ζ := by
    exact_mod_cast (by simpa only [hρcast] using hρ : (0 : ℝ) < (expandedRationalRho ζ : ℝ))
  have hzero : ∃ g : Fin n, ∀ i, u i g = 0 := by
    obtain ⟨g, hg⟩ := hzeroSource
    exact ⟨g, fun i => by exact_mod_cast hg i⟩
  have hAnswer := computedSourceRecovery_correct hn hk hd
    (expandedFixedAgentCount_pos ζ hn) hdiv hT hTtwo u
    (sourceValues_cast u hsource) hclasses hzero x hx e c (expandedRationalRho ζ) (ζ : ℝ)
    hEF he0 hesmall hc0 hcsmall hθsmall hgain hρrat
    (by simpa only [hρcast] using hρsmall)
    (by simpa only [hρcast] using hσsmall) hζreal
    (by simpa only [hρcast] using hρζ) hθζ heζ
    (by simpa only [hρcast] using hbudget) hgap hcopyBudget
  simpa only [recover?] using hAnswer


end FairDivision.FE.Hardness.ComputedFixedRecovery
