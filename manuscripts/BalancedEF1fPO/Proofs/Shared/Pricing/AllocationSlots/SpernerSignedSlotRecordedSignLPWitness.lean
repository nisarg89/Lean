import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRecordedSignLPGap

/-!
# Exact rational LP row-dual witness for a closed fixed-sign cell

This alternative to explicitly eliminating the network's zero-cost arc
potentials stores the rational standard-form LP row multipliers. There is one
multiplier per polynomially indexed row, and all constraints are weak affine
inequalities or one affine objective bound once `sign` and `S` are fixed.
The weak sign halfspaces admit either recorded sign when a price is zero.

The soundness theorem requires only row dual feasibility and value equality;
existence is conditional on the still-open fractional-to-integral flow
integrality theorem. No polynomial runtime follows from the finite LP
strong-duality theorem.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A fixed-sign exact rational LP witness at one query weight and price.
The row multipliers and query-dependent prices/weights are the continuous
variables; the sign pattern and selected integral slot map are fixed. -/
structure SpernerRecordedSlotLPWitnessRegion {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (eps : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (alpha : Fin n → ℚ) (price : Fin m → ℚ)
    (u : SpernerRecordedSlotLPRow n m → ℚ) : Prop where
  signCompatible : SpernerRecordedSignCompatible sign price
  assignmentFeasible : S.FeasibleForSign sign
  dualNonnegative : ∀ row, 0 ≤ u row
  dualColumns : ∀ edge : SpernerRecordedSlotLPEdge n m,
    (∑ row : SpernerRecordedSlotLPRow n m,
      u row * spernerRecordedSlotLPA sign row edge) ≤
        spernerRecordedSlotLPCost v alpha price eps sign edge
  dualValue :
    -spernerRecordedSlotScore v alpha price eps sign S ≤
      ∑ row : SpernerRecordedSlotLPRow n m,
        u row * spernerRecordedSlotLPB row

/-- Any point in the fixed-sign row-dual witness region makes the selected
assignment optimal among every feasible integral fixed-sign slot map. -/
theorem spernerRecordedSlotLPWitness_integralMax {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (eps : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (alpha : Fin n → ℚ) (price : Fin m → ℚ)
    (u : SpernerRecordedSlotLPRow n m → ℚ)
    (h : SpernerRecordedSlotLPWitnessRegion
      v eps sign S alpha price u) :
    ∀ T : SpernerSignedSlotAssignment n m,
      T.FeasibleForSign sign →
        spernerRecordedSlotScore v alpha price eps sign T ≤
          spernerRecordedSlotScore v alpha price eps sign S := by
  intro T hT
  have hweak := lp_weak_duality_finite_field
    (spernerRecordedSlotLPA sign)
    spernerRecordedSlotLPB
    (spernerRecordedSlotLPCost v alpha price eps sign)
    (spernerRecordedSlotLPOfAssignment T) u
    (spernerRecordedSlotLPOfAssignment_feasible sign T hT)
    ⟨h.dualNonnegative, h.dualColumns⟩
  rw [spernerRecordedSlotLPOfAssignment_cost] at hweak
  linarith [h.dualValue]

/-- The rational row-dual witness certifies the manuscript's balanced-score
maximum, including a stored negative sign at a zero-price boundary point. -/
theorem spernerRecordedSlotLPWitness_scoreMax {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (eps : ℚ) (heps : 0 ≤ eps)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (alpha : Fin n → ℚ) (price : Fin m → ℚ)
    (u : SpernerRecordedSlotLPRow n m → ℚ)
    (h : SpernerRecordedSlotLPWitnessRegion
      v eps sign S alpha price u) :
    FairDivision.Optimization.IsScoreMax
      (fun i g => (v i g : ℝ))
      (fun i => (alpha i : ℝ)) (fun g => (price g : ℝ))
      (eps : ℝ) S.allocation := by
  exact spernerRecordedSlot_affineMax_implies_scoreMax
    v alpha price eps heps sign h.signCompatible S h.assignmentFeasible
    (spernerRecordedSlotLPWitness_integralMax
      v eps sign S alpha price u h)

/-- Strong LP duality over `ℚ` supplies a closed-cell witness at an integral
maximum, conditional only on the explicit fractional-flow integrality
statement. The condition is not proved in this module. -/
theorem exists_spernerRecordedSlotLPWitness_of_dominance {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (eps : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (alpha : Fin n → ℚ) (price : Fin m → ℚ)
    (hprice : SpernerRecordedSignCompatible sign price)
    (hS : S.FeasibleForSign sign)
    (hdom : SpernerRecordedSlotLPIntegralDominance
      v alpha price eps sign)
    (hmax : ∀ T : SpernerSignedSlotAssignment n m,
      T.FeasibleForSign sign →
        spernerRecordedSlotScore v alpha price eps sign T ≤
          spernerRecordedSlotScore v alpha price eps sign S) :
    ∃ u : SpernerRecordedSlotLPRow n m → ℚ,
      SpernerRecordedSlotLPWitnessRegion
        v eps sign S alpha price u := by
  obtain ⟨u, hu, hcol, hval⟩ :=
    exists_spernerRecordedSlotLP_rationalDual_of_dominance
      v alpha price eps sign hdom S hS hmax
  exact ⟨u, ⟨hprice, hS, hu, hcol, hval⟩⟩

/-- The exact pointwise closed-sign witness endpoint. All nontrivial flow
integrality is exposed in `hdom`; the finite integral maximizer and rational
dual are then obtained separately. This is an existence result, not an
algorithm or a common witness over a Kuhn cell. -/
theorem exists_spernerRecordedSlotLPWitness_and_scoreMax_of_dominance
    {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) (eps : ℚ) (heps : 0 ≤ eps)
    (sign : Fin m → Bool) (alpha : Fin n → ℚ) (price : Fin m → ℚ)
    (hprice : SpernerRecordedSignCompatible sign price)
    (hdom : SpernerRecordedSlotLPIntegralDominance
      v alpha price eps sign) :
    ∃ (S : SpernerSignedSlotAssignment n m)
        (u : SpernerRecordedSlotLPRow n m → ℚ),
      SpernerRecordedSlotLPWitnessRegion
        v eps sign S alpha price u ∧
      FairDivision.Optimization.IsScoreMax
        (fun i g => (v i g : ℝ))
        (fun i => (alpha i : ℝ)) (fun g => (price g : ℝ))
        (eps : ℝ) S.allocation := by
  obtain ⟨S, hS, hmax⟩ :=
    exists_spernerRecordedSlot_integralMax
      hn v alpha price eps sign
  obtain ⟨u, hu⟩ :=
    exists_spernerRecordedSlotLPWitness_of_dominance
      v eps sign S alpha price hprice hS hdom hmax
  exact ⟨S, u, hu,
    spernerRecordedSlotLPWitness_scoreMax
      v eps heps sign S alpha price u hu⟩

end FairDivision.FE
