import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotShiftedCoefficients
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotResidualSumBits
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotSelectedValueBits
import Mathlib.Tactic

/-!
# Uniform height of the recorded positive-part and label branches

A branch-selected sum is collected before estimating its height. Its
residual terms share the original valuation denominator, while its constant
and endpoint-indicator terms are integer cardinalities. Thus this proof
never iterates the coarse rational-addition estimate through `n` terms.
The argument follows the manuscript's fixed positive-part regions.

Source writing only;
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

private abbrev branchBudget {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) : ℕ :=
  1 + Nat.size n + Nat.size m + rationalTableInputBits v +
    spernerRecordedQueryParameterBits rho eps lam M₀ gamma delta

private theorem branch_bits_neg (a : ℚ) : sparseRatBits (-a) = sparseRatBits a := by
  simp [sparseRatBits]

private theorem branch_bits_sub (a b : ℚ) :
    sparseRatBits (a - b) ≤ 1 + 2 * (sparseRatBits a + sparseRatBits b) := by
  simpa only [sub_eq_add_neg, branch_bits_neg] using sparseRatAdd_bits a (-b)

private theorem selectedResidual_bits {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (A : BalancedAllocation n m)
    (rho eps lam M₀ gamma delta : ℚ)
    (left right : Fin n → Fin n) (s : Finset (Fin n)) :
    sparseRatBits (spernerSelectedResidualSum hn hmn v A left right s) ≤
      5 * branchBudget v rho eps lam M₀ gamma delta := by
  have h := sparseRatBits_spernerSelectedResidualSum_le_inputBits
    hn hmn v A left right s
  have hsize : Nat.size (2 * m + 2) ≤ Nat.size m + 3 := by
    have ha := natSize_mul_le 2 (m + 1)
    have hb := natSize_succ_le m
    change Nat.size (2 * (m + 1)) ≤ 2 + Nat.size (m + 1) at ha
    have heq : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [heq]
    omega
  unfold branchBudget spernerRecordedQueryParameterBits
  omega

private theorem card_bits {n : ℕ} (s : Finset (Fin n)) :
    sparseRatBits (s.card : ℚ) ≤ Nat.size n + 1 := by
  have hc : s.card ≤ n := (Finset.card_le_card (Finset.subset_univ s)).trans_eq (by simp)
  have hs := Nat.size_le_size hc
  simpa [sparseRatBits] using Nat.add_le_add_right hs 1

/-- Collect the constant of an arbitrary selected family of shifted edges.
Only one residual sum and one integer count remain. -/
private theorem selected_constants_eq {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (v : Fin n → Fin m → ℚ)
    (A : BalancedAllocation n m) (rho gamma delta : ℚ)
    (left right : Fin n → Fin n) (s : Finset (Fin n)) :
    (∑ j ∈ s, (shiftedFlowArgumentAffine rho gamma delta
      (rationalFairnessResidual hn hmn v A) (left j) (right j)).constant) =
      rho * spernerSelectedResidualSum hn hmn v A left right s -
        (4 * delta) * (s.card : ℚ) := by
  simp only [shiftedFlowArgumentAffine_constant_eq, Finset.sum_sub_distrib,
    ← Finset.mul_sum, spernerSelectedResidualSum, Finset.sum_const,
    nsmul_eq_mul]
  ring

/-- Collect a weight coefficient before taking its binary height. The
endpoint indicators contribute two counts, rather than `n` rational sums. -/
private theorem selected_coefficients_eq {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (v : Fin n → Fin m → ℚ)
    (A : BalancedAllocation n m) (rho gamma delta : ℚ)
    (left right : Fin n → Fin n) (s : Finset (Fin n)) (k : Fin n) :
    (∑ j ∈ s, (shiftedFlowArgumentAffine rho gamma delta
      (rationalFairnessResidual hn hmn v A) (left j) (right j)).coefficient k) =
      (1 - (n : ℚ) * rho) * spernerSelectedResidualSum hn hmn v A left right
        (s.filter (fun j => k = left j)) +
      gamma * (1 - (n : ℚ) * rho) *
        (((s.filter (fun j => k = right j)).card : ℚ) -
          ((s.filter (fun j => k = left j)).card : ℚ)) := by
  classical
  have hindicator (p : Fin n → Prop) [DecidablePred p] (a : ℚ) :
      (∑ j ∈ s, if p j then a else 0) = (s.filter p).card * a := by
    rw [← Finset.sum_filter]
    simp
  simp only [shiftedFlowArgumentAffine_coefficient_eq,
    Finset.sum_add_distrib]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    hindicator (fun j => k = right j), hindicator (fun j => k = left j)]
  congr 1
  · simp only [spernerSelectedResidualSum, Finset.sum_filter, Finset.mul_sum,
      mul_ite, mul_zero]
  · ring

private theorem selected_constants_bits {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (v : Fin n → Fin m → ℚ)
    (A : BalancedAllocation n m) (rho eps lam M₀ gamma delta : ℚ)
    (left right : Fin n → Fin n) (s : Finset (Fin n)) :
    sparseRatBits (∑ j ∈ s, (shiftedFlowArgumentAffine rho gamma delta
      (rationalFairnessResidual hn hmn v A) (left j) (right j)).constant) ≤
      64 * branchBudget v rho eps lam M₀ gamma delta := by
  rw [selected_constants_eq hn hmn v A]
  have hs := selectedResidual_bits hn hmn v A rho eps lam M₀ gamma delta left right s
  have hc := card_bits s
  have hp := sparseRatMul_bits rho (spernerSelectedResidualSum hn hmn v A left right s)
  have h4 := sparseRatMul_bits 4 delta
  have hcount := sparseRatMul_bits (4 * delta) (s.card : ℚ)
  have hd := branch_bits_sub
    (rho * spernerSelectedResidualSum hn hmn v A left right s)
    ((4 * delta) * (s.card : ℚ))
  have hfour : sparseRatBits (4 : ℚ) = 4 := by decide
  rw [hfour] at h4
  unfold branchBudget spernerRecordedQueryParameterBits at *
  omega

private theorem selected_coefficients_bits {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (v : Fin n → Fin m → ℚ)
    (A : BalancedAllocation n m) (rho eps lam M₀ gamma delta : ℚ)
    (left right : Fin n → Fin n) (s : Finset (Fin n)) (k : Fin n) :
    sparseRatBits (∑ j ∈ s, (shiftedFlowArgumentAffine rho gamma delta
      (rationalFairnessResidual hn hmn v A) (left j) (right j)).coefficient k) ≤
      128 * branchBudget v rho eps lam M₀ gamma delta := by
  rw [selected_coefficients_eq hn hmn v A]
  have hs := selectedResidual_bits hn hmn v A rho eps lam M₀ gamma delta left right
    (s.filter (fun j => k = left j))
  have hc₁ := card_bits (s.filter (fun j => k = right j))
  have hc₂ := card_bits (s.filter (fun j => k = left j))
  have hslope := sparseRatBits_membershipWeightSlope_le n rho
  have hres := sparseRatMul_bits (1 - (n : ℚ) * rho)
    (spernerSelectedResidualSum hn hmn v A left right (s.filter (fun j => k = left j)))
  have hcounts := branch_bits_sub
    (((s.filter (fun j => k = right j)).card : ℚ))
    (((s.filter (fun j => k = left j)).card : ℚ))
  have hgamma := sparseRatMul_bits gamma (1 - (n : ℚ) * rho)
  have hcorrection := sparseRatMul_bits (gamma * (1 - (n : ℚ) * rho))
    ((((s.filter (fun j => k = right j)).card : ℚ)) -
      (((s.filter (fun j => k = left j)).card : ℚ)))
  have hadd := sparseRatAdd_bits
    ((1 - (n : ℚ) * rho) * spernerSelectedResidualSum hn hmn v A left right
      (s.filter (fun j => k = left j)))
    (gamma * (1 - (n : ℚ) * rho) *
      ((((s.filter (fun j => k = right j)).card : ℚ)) -
        (((s.filter (fun j => k = left j)).card : ℚ))))
  unfold branchBudget spernerRecordedQueryParameterBits at *
  omega

/-- All four branch coefficient targets hold uniformly for every discrete
recording. No residual-height or finite-sum premise remains. -/
theorem spernerRecordedSlotBranchPolynomialHeight {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ) :
    SpernerRecordedSlotBranchPolynomialHeight hn hmn v rho eps lam M₀ gamma delta := by
  intro T i j k
  let P := branchBudget v rho eps lam M₀ gamma delta
  have hP : 1 ≤ P := by unfold P branchBudget; omega
  have hm : 0 < m := hn.trans_le hmn
  have hbudget : 1024 * P ≤ spernerRecordedSlotQueryBitBudget v rho eps lam M₀ gamma delta := by
    unfold spernerRecordedSlotQueryBitBudget spernerRecordedSlotQueryEvalBudget
    change 1024 * P ≤ 1 + 4 * (64 * (n + 1) * (m + 1) * P)
    have hnm : 4 ≤ (n + 1) * (m + 1) := by nlinarith
    nlinarith
  let outgoing : Finset (Fin n) := Finset.univ.filter (fun a => i ≠ a ∧ T.flowBranch i a)
  let incoming : Finset (Fin n) := Finset.univ.filter (fun a => a ≠ i ∧ T.flowBranch a i)
  have hconstant : (T.divergenceAffine hn hmn v rho gamma delta i).constant =
      (∑ a ∈ outgoing, (shiftedFlowArgumentAffine rho gamma delta
        (T.residual hn hmn v) i a).constant) -
      (∑ a ∈ incoming, (shiftedFlowArgumentAffine rho gamma delta
        (T.residual hn hmn v) a i).constant) := by
    rw [SpernerRecordedSlotCommonTemplate.divergenceAffine,
      shiftedDivergenceAffine_constant_eq]
    simp only [outgoing, incoming, Finset.sum_filter,
      shiftedFlowArgumentAffine_constant_eq]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> split_ifs <;> simp_all
  have hcoefficient : (T.divergenceAffine hn hmn v rho gamma delta i).coefficient k =
      (∑ a ∈ outgoing, (shiftedFlowArgumentAffine rho gamma delta
        (T.residual hn hmn v) i a).coefficient k) -
      (∑ a ∈ incoming, (shiftedFlowArgumentAffine rho gamma delta
        (T.residual hn hmn v) a i).coefficient k) := by
    rw [SpernerRecordedSlotCommonTemplate.divergenceAffine,
      shiftedDivergenceAffine_coefficient_eq]
    simp only [outgoing, incoming, Finset.sum_filter]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> split_ifs <;> simp_all
  have hout₀ := selected_constants_bits hn hmn v T.allocation rho eps lam M₀ gamma delta
    (fun _ => i) id outgoing
  have hin₀ := selected_constants_bits hn hmn v T.allocation rho eps lam M₀ gamma delta
    id (fun _ => i) incoming
  have hout₁ := selected_coefficients_bits hn hmn v T.allocation rho eps lam M₀ gamma delta
    (fun _ => i) id outgoing k
  have hin₁ := selected_coefficients_bits hn hmn v T.allocation rho eps lam M₀ gamma delta
    id (fun _ => i) incoming k
  have hsingle₀ := selected_constants_bits hn hmn v T.allocation rho eps lam M₀ gamma delta
    (fun _ => i) (fun _ => j) {i}
  have hsingle₁ := selected_coefficients_bits hn hmn v T.allocation rho eps lam M₀ gamma delta
    (fun _ => i) (fun _ => j) {i} k
  simp only [Finset.sum_singleton] at hsingle₀ hsingle₁
  have hd₀ := branch_bits_sub
    (∑ a ∈ outgoing, (shiftedFlowArgumentAffine rho gamma delta (T.residual hn hmn v) i a).constant)
    (∑ a ∈ incoming, (shiftedFlowArgumentAffine rho gamma delta (T.residual hn hmn v) a i).constant)
  have hd₁ := branch_bits_sub
    (∑ a ∈ outgoing, (shiftedFlowArgumentAffine rho gamma delta (T.residual hn hmn v) i a).coefficient k)
    (∑ a ∈ incoming, (shiftedFlowArgumentAffine rho gamma delta (T.residual hn hmn v) a i).coefficient k)
  change sparseRatBits (∑ a ∈ outgoing,
    (shiftedFlowArgumentAffine rho gamma delta (T.residual hn hmn v) i a).constant) ≤
      64 * P at hout₀
  change sparseRatBits (∑ a ∈ incoming,
    (shiftedFlowArgumentAffine rho gamma delta (T.residual hn hmn v) a i).constant) ≤
      64 * P at hin₀
  change sparseRatBits (∑ a ∈ outgoing,
    (shiftedFlowArgumentAffine rho gamma delta (T.residual hn hmn v) i a).coefficient k) ≤
      128 * P at hout₁
  change sparseRatBits (∑ a ∈ incoming,
    (shiftedFlowArgumentAffine rho gamma delta (T.residual hn hmn v) a i).coefficient k) ≤
      128 * P at hin₁
  change sparseRatBits _ ≤ _ ∧ sparseRatBits _ ≤ _ ∧ sparseRatBits _ ≤ _ ∧ sparseRatBits _ ≤ _
  rw [hconstant, hcoefficient]
  dsimp only [P] at *
  exact ⟨hsingle₀.trans (by omega), hsingle₁.trans (by omega), by omega, by omega⟩

end FairDivision.FE
