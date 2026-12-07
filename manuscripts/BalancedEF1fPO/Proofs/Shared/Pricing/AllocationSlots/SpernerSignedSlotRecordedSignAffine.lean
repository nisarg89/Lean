import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRecordedSignRealization

/-!
# Affine signed-slot objective in a closed recorded-sign region

The pointwise score uses a canonical sign to represent the absolute price.
For a fixed sign choice, the manuscript instead writes the edge magnitude as
`p_g` or `-p_g`. Its weak sign rows make this equal to `|p_g|`, including at
zero, while the fixed-sign expression is affine in the price variables. This
module supplies the objective identity needed to encode a closed cell-witness
polyhedron. It does not yet construct the max-flow dual rows.

Compiled with a focused standard-axiom audit (2026-10-31).
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Signed magnitude with a sign recorded independently of the current
price. The weak sign rows make it nonnegative. -/
def spernerRecordedSignedMagnitude {m : ℕ}
    (sign : Fin m → Bool) (price : Fin m → ℚ) (g : Fin m) : ℚ :=
  if sign g then price g else -price g

/-- The pointwise magnitude is the ordinary rational absolute value. -/
theorem spernerSignedMagnitude_eq_abs {m : ℕ}
    (price : Fin m → ℚ) (g : Fin m) :
    spernerSignedMagnitude price g = |price g| := by
  by_cases hp : 0 ≤ price g
  · simp [spernerSignedMagnitude, spernerPriceSign, hp, abs_of_nonneg hp]
  · have hn : price g ≤ 0 := le_of_lt (lt_of_not_ge hp)
    simp [spernerSignedMagnitude, spernerPriceSign, hp, abs_of_nonpos hn]

/-- On the manuscript's weak closed sign region, the affine signed
magnitude agrees with the pointwise absolute magnitude, including zero. -/
theorem spernerRecordedSignedMagnitude_eq_pointwise {m : ℕ}
    (sign : Fin m → Bool) (price : Fin m → ℚ)
    (hprice : SpernerRecordedSignCompatible sign price) (g : Fin m) :
    spernerRecordedSignedMagnitude sign price g =
      spernerSignedMagnitude price g := by
  rw [spernerSignedMagnitude_eq_abs]
  exact spernerRecordedSign_magnitude_eq_abs sign price hprice g

/-- The signed-slot objective with the sign fixed before price variation.
For fixed `sign` and `S`, every summand is affine in `alpha` and `price`. -/
def spernerRecordedSlotScore {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ)
    (sign : Fin m → Bool)
    (S : SpernerSignedSlotAssignment n m) : ℚ :=
  Finset.univ.sum (fun g : Fin m =>
    alpha (S.slot g).1 * v (S.slot g).1 g +
      eps * (((m / n + 1 : ℕ) : ℚ) - ((S.slot g).2.2.val : ℚ)) *
        spernerRecordedSignedMagnitude sign price g)

/-- On the weak recorded-sign halfspaces, the affine objective equals the
pointwise integral flow objective exactly, even at zero-price ties. -/
theorem spernerRecordedSlotScore_eq_pointwise {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ)
    (sign : Fin m → Bool)
    (hprice : SpernerRecordedSignCompatible sign price)
    (S : SpernerSignedSlotAssignment n m) :
    spernerRecordedSlotScore v alpha price eps sign S =
      spernerSignedSlotScore v alpha price eps S := by
  unfold spernerRecordedSlotScore spernerSignedSlotScore
  apply Finset.sum_congr rfl
  intro g _
  rw [spernerRecordedSignedMagnitude_eq_pointwise sign price hprice g]

/-- Fixed-sign objective coefficients commute with rational affine
interpolation of weights and prices. This is the elementary algebra behind
the manuscript's closed polyhedral witness region. -/
theorem spernerRecordedSlotScore_mix {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (eps t : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (alpha₀ alpha₁ : Fin n → ℚ) (price₀ price₁ : Fin m → ℚ) :
    spernerRecordedSlotScore v (rationalAffineMix t alpha₀ alpha₁)
        (rationalAffineMix t price₀ price₁) eps sign S =
      t * spernerRecordedSlotScore v alpha₀ price₀ eps sign S +
        (1 - t) *
          spernerRecordedSlotScore v alpha₁ price₁ eps sign S := by
  unfold spernerRecordedSlotScore
  calc
    (∑ g : Fin m,
      (rationalAffineMix t alpha₀ alpha₁ (S.slot g).1 *
          v (S.slot g).1 g +
        eps * (((m / n + 1 : ℕ) : ℚ) - ((S.slot g).2.2.val : ℚ)) *
          spernerRecordedSignedMagnitude sign
            (rationalAffineMix t price₀ price₁) g)) =
      ∑ g : Fin m,
        (t * (alpha₀ (S.slot g).1 * v (S.slot g).1 g +
          eps * (((m / n + 1 : ℕ) : ℚ) - ((S.slot g).2.2.val : ℚ)) *
            spernerRecordedSignedMagnitude sign price₀ g) +
        (1 - t) * (alpha₁ (S.slot g).1 * v (S.slot g).1 g +
          eps * (((m / n + 1 : ℕ) : ℚ) - ((S.slot g).2.2.val : ℚ)) *
            spernerRecordedSignedMagnitude sign price₁ g)) := by
          apply Finset.sum_congr rfl
          intro g _
          simp only [rationalAffineMix, spernerRecordedSignedMagnitude]
          split_ifs <;> ring
    _ = t * (∑ g : Fin m,
          (alpha₀ (S.slot g).1 * v (S.slot g).1 g +
          eps * (((m / n + 1 : ℕ) : ℚ) - ((S.slot g).2.2.val : ℚ)) *
            spernerRecordedSignedMagnitude sign price₀ g)) +
        (1 - t) * (∑ g : Fin m,
          (alpha₁ (S.slot g).1 * v (S.slot g).1 g +
          eps * (((m / n + 1 : ℕ) : ℚ) - ((S.slot g).2.2.val : ℚ)) *
            spernerRecordedSignedMagnitude sign price₁ g)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]


/-- A fixed-sign affine-flow maximum projects to the manuscript's balanced
score maximum throughout the weak closed sign region. This is the precise
conclusion later required of the flow-dual witness rows. -/
theorem spernerRecordedSlot_affineMax_implies_scoreMax {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (heps : 0 ≤ eps)
    (sign : Fin m → Bool)
    (hprice : SpernerRecordedSignCompatible sign price)
    (S : SpernerSignedSlotAssignment n m)
    (hS : S.FeasibleForSign sign)
    (hmax : ∀ T : SpernerSignedSlotAssignment n m,
      T.FeasibleForSign sign →
        spernerRecordedSlotScore v alpha price eps sign T ≤
          spernerRecordedSlotScore v alpha price eps sign S) :
    IsScoreMax (fun i g => (v i g : ℝ))
      (fun i => (alpha i : ℝ)) (fun g => (price g : ℝ))
      (eps : ℝ) S.allocation := by
  apply spernerRecordedSlot_max_implies_scoreMax
    v alpha price eps heps sign hprice S hS
  intro T hT
  rw [← spernerRecordedSlotScore_eq_pointwise
      v alpha price eps sign hprice T,
    ← spernerRecordedSlotScore_eq_pointwise
      v alpha price eps sign hprice S]
  exact hmax T hT

end FairDivision.FE
