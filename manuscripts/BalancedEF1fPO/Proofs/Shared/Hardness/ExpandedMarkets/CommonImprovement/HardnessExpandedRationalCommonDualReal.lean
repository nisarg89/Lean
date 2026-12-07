import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonDual
import Mathlib.Tactic

/-!
# Real interpretation of the exact rational supporting prices

The rational LP output supplies precisely the real supporting-price
conditions used in the FE Section 4 recovery proof.  Weak duality then
turns its already proved upper slack bound into equality with the
common-improvement number, without selecting a real optimum.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

/-- Casting the rational slack formula gives the paper's real
supporting-price predicate. -/
theorem rational_support_cast {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (α ξ p s : Fin A → ℚ)
    (hsupport : ∀ i g, α i * w i g ≤ ξ i + p g)
    (hslack : ∀ i, s i = slackRat w x α ξ p i) :
    IsMatchingPriceSupport
      (fun i g => (w i g : ℝ))
      (fun i g => (x i g : ℝ))
      (fun i => (α i : ℝ))
      (fun i => (ξ i : ℝ))
      (fun g => (p g : ℝ))
      (fun i => (s i : ℝ)) := by
  constructor
  · intro i g
    have hi : ((α i * w i g : ℚ) : ℝ) ≤
        ((ξ i + p g : ℚ) : ℝ) :=
      (Rat.cast_le (K := ℝ)).mpr (hsupport i g)
    simpa only [Rat.cast_mul, Rat.cast_add] using hi
  · intro i
    have hi := congrArg (fun q : ℚ => (q : ℝ)) (hslack i)
    simpa [slackRat, spendingRat, matchingSpending,
      ownUtility, crossValue, Rat.cast_sum, Rat.cast_mul,
      mul_comm] using hi

/-- The exact solver reply yields rational normalized dual numbers,
with real total slack equal to the manuscript's common gain. -/
theorem exists_rational_commonDual_realCertificate {A : ℕ}
    (hA : 0 < A)
    (w x : Fin A → Fin A → ℚ)
    (hw : ∀ i g,
      0 ≤ (w i g : ℝ) ∧ (w i g : ℝ) ≤ 1)
    (hx : IsMatchingFractional
      (fun i g => (x i g : ℝ))) :
    ∃ α ξ p s : Fin A → ℚ,
      (∀ i, 0 ≤ α i) ∧
      (∑ i : Fin A, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧
      (∀ g, 0 ≤ p g) ∧
      IsMatchingPriceSupport
        (fun i g => (w i g : ℝ))
        (fun i g => (x i g : ℝ))
        (fun i => (α i : ℝ))
        (fun i => (ξ i : ℝ))
        (fun g => (p g : ℝ))
        (fun i => (s i : ℝ)) ∧
      (∀ i, 0 ≤ s i) ∧
      ((∑ i : Fin A, s i : ℚ) : ℝ) =
        commonGainSup
          (fun i g => (w i g : ℝ))
          (fun i g => (x i g : ℝ)) ∧
      (∀ g h, (∀ i, w i g = w i h) → p g = p h) ∧
      (∀ g, (∀ i, w i g = 0) → p g = 0) ∧
      p = minimalPriceRat hA w α ξ := by
  obtain ⟨primal, dual, α, ξ, p, s,
    hreply, hαdef, hξdef, hpdef, hslack,
    hα, hαsum, hξ, hp, hsupport,
    hsumle, hidentical, hzero⟩ :=
    exists_rational_commonDual_normalized hA w x hw hx
  let wr : Fin A → Fin A → ℝ :=
    fun i g => (w i g : ℝ)
  let xr : Fin A → Fin A → ℝ :=
    fun i g => (x i g : ℝ)
  let αr : Fin A → ℝ := fun i => (α i : ℝ)
  let ξr : Fin A → ℝ := fun i => (ξ i : ℝ)
  let pr : Fin A → ℝ := fun g => (p g : ℝ)
  let sr : Fin A → ℝ := fun i => (s i : ℝ)
  have hsupportReal :
      IsMatchingPriceSupport wr xr αr ξr pr sr :=
    rational_support_cast w x α ξ p s hsupport hslack
  have hαReal : ∀ i, 0 ≤ αr i := by
    intro i
    change (0 : ℝ) ≤ (α i : ℝ)
    exact (Rat.cast_nonneg (K := ℝ)).mpr (hα i)
  have hαsumReal : (∑ i : Fin A, αr i) = 1 := by
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) hαsum
    simpa only [Rat.cast_sum, Rat.cast_one, αr] using hcast
  have hsumge := commonGainSup_le_supportSlack hA wr xr
    hw hx αr ξr pr sr hαReal hαsumReal hsupportReal
  have hsumReal : (∑ i : Fin A, sr i) =
      commonGainSup wr xr := by
    have hcast : ((∑ i : Fin A, s i : ℚ) : ℝ) =
        ∑ i : Fin A, sr i := by
      simp [sr, Rat.cast_sum]
    rw [hcast] at hsumle
    exact le_antisymm hsumle hsumge
  have hsnonneg : ∀ i, 0 ≤ s i := by
    intro i
    have hi : (0 : ℝ) ≤ (s i : ℝ) :=
      matchingPriceSupport_slack_nonneg
        wr xr αr ξr pr sr hx hsupportReal i
    exact (Rat.cast_nonneg (K := ℝ)).mp hi
  refine ⟨α, ξ, p, s, hα, hαsum, hξ, hp,
    hsupportReal, hsnonneg, ?_, hidentical, hzero, hpdef⟩
  simpa [sr, Rat.cast_sum] using hsumReal

end RationalCommonLP
end FairDivision.FE.Hardness
