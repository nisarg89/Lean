import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerExactToIntegralHardnessMath
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessValueTransforms

/-!
# Exact replication: lifting a fractional Pareto improvement

This is the new mathematical step in the current manuscript's
`thm:exact-balanced-hardness` (commit 01aad738bb43311e6f71ec684395b92969a950d5).
It imports only existing mathematical owners, not the PPAD/FP backend or any
machine implementation. Copy counts and physical/owner reindexing retain
exactly their existing definitions.

A source matching `y` lifts by giving agent `i` the fraction `y i g` of
*each* of the `Q` labeled copies of good `g`. The lift is complete and has
row mass exactly `Q`; both lifted and integral utilities are
`Q * (source utility - κ)`. Thus constrained fractional PO of the copied
allocation implies exact PO of the decoded matching. No rounding theorem,
constant alphabet, or approximate Pareto comparison is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace FEBlueprint.ExactReplication

open FairDivision FairDivision.FE.Hardness
open FairDivision.FE.SpernerExactToIntegralHardness

variable {n Q : ℕ}

/-- The paper's copied utility table; goods use `κ = 0`, chores `κ = 2`. -/
def copiedValues (w : Fin n → Fin n → ℝ) (κ : ℝ) :
    Fin n → Fin (n * Q) → ℝ :=
  fun i h => w i (finProdFinEquiv.symm h).1 - κ

/-- Give the same source fraction to every labeled copy of a good. -/
def fractionalLift (y : Fin n → Fin n → ℝ) :
    Fin n → Fin (n * Q) → ℝ :=
  fun i h => y i (finProdFinEquiv.symm h).1

/-- Reindex a physical-item sum by the existing good/copy equivalence. -/
private theorem sum_physical (f : Fin n × Fin Q → ℝ) :
    (∑ h : Fin (n * Q), f (finProdFinEquiv.symm h)) =
      ∑ g : Fin n, ∑ c : Fin Q, f (g, c) := by
  calc
    _ = ∑ gc : Fin n × Fin Q, f gc :=
      Fintype.sum_equiv (finProdFinEquiv.symm :
        Fin (n * Q) ≃ Fin n × Fin Q) _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.sum_prod_type]

/-- Each lifted row contains `Q` units, not a rounded or approximate quota. -/
theorem fractionalLift_row (y : Fin n → Fin n → ℝ)
    (hy : IsMatchingFractional y) (i : Fin n) :
    ∑ h : Fin (n * Q), fractionalLift y i h = (Q : ℝ) := by
  unfold fractionalLift
  rw [sum_physical (fun gc : Fin n × Fin Q => y i gc.1)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, hy.2.1 i, mul_one]

/-- The lifted source allocation is feasible in the *existing* balanced
fractional polytope used by `IsConstrainedFPO`. -/
theorem fractionalLift_balanced (hn : 0 < n)
    (y : Fin n → Fin n → ℝ) (hy : IsMatchingFractional y) :
    IsBalancedFractional (fractionalLift (Q := Q) y) := by
  refine ⟨fun i h => hy.1 i (finProdFinEquiv.symm h).1, ?_, ?_⟩
  · intro h
    exact hy.2.2 (finProdFinEquiv.symm h).1
  · intro i
    have hdiv : n * Q / n = Q := by
      simpa only [Nat.mul_comm] using Nat.mul_div_left Q hn
    rw [fractionalLift_row y hy i, hdiv]
    exact ⟨le_rfl, le_add_of_nonneg_right (by norm_num)⟩

/-- The shift subtracts the same `κ * Q` from every lifted bundle utility. -/
theorem fractionalLift_value (w y : Fin n → Fin n → ℝ) (κ : ℝ)
    (hy : IsMatchingFractional y) (i : Fin n) :
    fractionalValue (copiedValues (Q := Q) w κ) (fractionalLift y) i =
      (Q : ℝ) * (crossValue w y i i - κ) := by
  unfold fractionalValue fractionalLift copiedValues
  rw [sum_physical (fun gc : Fin n × Fin Q =>
    y i gc.1 * (w i gc.1 - κ))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hy.2.1 i, one_mul, crossValue]

/-- Integral copied utility equals the source aggregate utility, with the
same exact shift and scale as the fractional lift. This is `eq:tv-utility`. -/
theorem copied_value (hn : 0 < n) (hQ : 0 < Q)
    (w : Fin n → Fin n → ℝ) (κ : ℝ) (A : Allocation n (n * Q))
    (hA : IsBalanced A) (i j : Fin n) :
    additiveValue (copiedValues w κ) i (bundle A j) =
      (Q : ℝ) * (crossValue w (aggregateCopies (copied A)) i j - κ) := by
  have hquota := quota_of_balanced hn A hA
  have htype : IsTypeConstantCopiedTable (copiedValues (Q := Q) w κ)
      (fun a g => w a g - κ) := by
    intro a gc
    simp only [copiedValues, Equiv.symm_apply_apply]
  have hshift :
      replicatedValue (fun a g => w a g - κ) (copied A) i j =
        replicatedValue w (copied A) i j - (Q : ℝ) * κ := by
    simpa only [sub_eq_add_neg, mul_neg] using
      replicatedValue_add_const w (copied A) hquota i j (-κ)
  have hscale : (Q : ℝ) * crossValue w (aggregateCopies (copied A)) i j =
      replicatedValue w (copied A) i j := by
    rw [aggregateCopies_crossValue]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ))
  rw [← physical_value (copiedValues w κ) A i j,
    physicalCopiedValue_eq_replicatedValue _ _ htype, hshift, mul_sub, hscale]

/-- The decisive new transfer in the exact rational hardness proof: **every**
real doubly stochastic Pareto improvement would lift to a balanced fractional
improvement of the copied allocation. The statement is independent of which
of the two fairness properties was requested from that allocation. -/
theorem matchingPO_of_constrainedFPO (hn : 0 < n) (hQ : 0 < Q)
    (w : Fin n → Fin n → ℝ) (κ : ℝ) (A : Allocation n (n * Q))
    (hA : IsBalanced A) (hPO : IsConstrainedFPO (copiedValues w κ) A) :
    IsMatchingPO w (aggregateCopies (copied A)) := by
  refine ⟨aggregateCopies_matching hQ (copied A) (quota_of_balanced hn A hA), ?_⟩
  intro y hy hImproves
  apply hPO (fractionalLift y) (fractionalLift_balanced hn y hy)
  have hQreal : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  constructor
  · intro i
    rw [copied_value hn hQ w κ A hA i i, fractionalLift_value w y κ hy i]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hImproves.1 i) κ) (le_of_lt hQreal)
  · obtain ⟨i, hi⟩ := hImproves.2
    refine ⟨i, ?_⟩
    rw [copied_value hn hQ w κ A hA i i, fractionalLift_value w y κ hy i]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hi κ) hQreal

end FEBlueprint.ExactReplication

#print axioms FEBlueprint.ExactReplication.fractionalLift_balanced
#print axioms FEBlueprint.ExactReplication.copied_value
#print axioms FEBlueprint.ExactReplication.matchingPO_of_constrainedFPO
