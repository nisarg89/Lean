import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotResidualBits
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotQueryCoefficients

/-!
# Explicit coefficients of fixed-branch shifted fairness flows

The manuscript's positive-part signs are fixed in one closed cell. Every
shifted-flow argument then has one constant and at most two nonzero weight
coefficients. Its divergence is a sum of at most two such branch-selected
families. The exact formulas below expose the shared valuation-table
residual denominator needed for a polynomial coefficient-height proof.

 The finite-sum
height bound for the branch-selected divergence remains a separate target.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The constant of one unbranched shifted-flow argument. -/
theorem shiftedFlowArgumentAffine_constant_eq {n : ℕ}
    (rho gamma delta : ℚ) (f : Fin n → Fin n → ℚ)
    (i j : Fin n) :
    (shiftedFlowArgumentAffine rho gamma delta f i j).constant =
      rho * f i j - 4 * delta := by
  simp [shiftedFlowArgumentAffine, RationalAffine.add,
    RationalAffine.sub, RationalAffine.neg, RationalAffine.smul,
    RationalAffine.const, membershipWeightAffine]
  ring

/-- The coefficient of one weight in a shifted-flow argument. It is zero
away from the two endpoint agents. -/
theorem shiftedFlowArgumentAffine_coefficient_eq {n : ℕ}
    (rho gamma delta : ℚ) (f : Fin n → Fin n → ℚ)
    (i j k : Fin n) :
    (shiftedFlowArgumentAffine rho gamma delta f i j).coefficient k =
      (if k = i then (1 - (n : ℚ) * rho) * f i j else 0) +
        gamma *
          ((if k = j then 1 - (n : ℚ) * rho else 0) -
            (if k = i then 1 - (n : ℚ) * rho else 0)) := by
  simp [shiftedFlowArgumentAffine, RationalAffine.add,
    RationalAffine.sub, RationalAffine.neg, RationalAffine.smul,
    RationalAffine.const, membershipWeightAffine]
  split_ifs <;> ring

/-- Every fixed-branch divergence constant is an explicit difference of
branch-selected residual terms with one common input denominator. -/
theorem shiftedDivergenceAffine_constant_eq {n : ℕ}
    (rho gamma delta : ℚ) (f : Fin n → Fin n → ℚ)
    (branch : Fin n → Fin n → Bool) (i : Fin n) :
    (shiftedDivergenceAffine rho gamma delta f branch i).constant =
      (∑ j : Fin n,
        if i = j then 0 else
          if branch i j then rho * f i j - 4 * delta else 0) -
      (∑ j : Fin n,
        if j = i then 0 else
          if branch j i then rho * f j i - 4 * delta else 0) := by
  simp [shiftedDivergenceAffine, RationalAffine.sub,
    RationalAffine.add, RationalAffine.neg, RationalAffine.sum,
    shiftedFlowBranchAffine, RationalAffine.positiveBranch,
    RationalAffine.zero, shiftedFlowArgumentAffine_constant_eq, apply_ite, sub_eq_add_neg]

/-- Each fixed-branch divergence weight coefficient is an explicit
finite sum of the two-endpoint formulas above. -/
theorem shiftedDivergenceAffine_coefficient_eq {n : ℕ}
    (rho gamma delta : ℚ) (f : Fin n → Fin n → ℚ)
    (branch : Fin n → Fin n → Bool) (i k : Fin n) :
    (shiftedDivergenceAffine rho gamma delta f branch i).coefficient k =
      (∑ j : Fin n,
        if i = j then 0 else
          if branch i j then
            (shiftedFlowArgumentAffine rho gamma delta f i j).coefficient k
          else 0) -
      (∑ j : Fin n,
        if j = i then 0 else
          if branch j i then
            (shiftedFlowArgumentAffine rho gamma delta f j i).coefficient k
          else 0) := by
  have hterm (a b : Fin n) :
      (shiftedFlowBranchAffine rho gamma delta f branch a b).coefficient k =
        if a = b then 0 else
          if branch a b then
            (shiftedFlowArgumentAffine rho gamma delta f a b).coefficient k
          else 0 := by
    by_cases hab : a = b <;> cases hb : branch a b <;>
      simp [shiftedFlowBranchAffine, RationalAffine.positiveBranch,
        RationalAffine.zero, hab, hb]
  have hout :
      (∑ j : Fin n,
        (shiftedFlowBranchAffine rho gamma delta f branch i j).coefficient k) =
      ∑ j : Fin n,
        if i = j then 0 else
          if branch i j then
            (shiftedFlowArgumentAffine rho gamma delta f i j).coefficient k
          else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    exact hterm i j
  have hin :
      (∑ j : Fin n,
        (shiftedFlowBranchAffine rho gamma delta f branch j i).coefficient k) =
      ∑ j : Fin n,
        if j = i then 0 else
          if branch j i then
            (shiftedFlowArgumentAffine rho gamma delta f j i).coefficient k
          else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    exact hterm j i
  simpa only [shiftedDivergenceAffine, RationalAffine.sub,
    RationalAffine.add, RationalAffine.neg, RationalAffine.sum, sub_eq_add_neg]
    using congrArg₂ (fun a b : ℚ => a + -b) hout hin

end FairDivision.FE
