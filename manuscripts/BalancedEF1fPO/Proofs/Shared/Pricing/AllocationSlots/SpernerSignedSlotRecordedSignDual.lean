import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRecordedSignAffine
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotNetwork

/-!
# Fixed-sign finite dual for the manuscript's signed-slot flow

After the item/source and slot/agent conservation equations are eliminated,
the signed-slot max-cost flow is the assignment LP with one item row, one
unit-capacity slot row, and lower/upper agent quota rows. The dual variables
below are respectively free item potentials, nonnegative slot-capacity
multipliers, and nonnegative upper/lower agent-quota multipliers. Its edge
inequalities are imposed only on slots with the recorded sign of that item.
This is a polynomial-row description for a fixed sign pattern, not a
conjunction over all allocations.

The objective is affine in weights and prices for fixed signs and slots.
Primal-dual equality certifies a maximum. Existence and polynomial-bit
construction of an exact equality witness remain open.

Compiled with a focused standard-axiom audit (2026-10-31).
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The manuscript's item-to-slot score with its price sign recorded before
price variation. -/
def spernerRecordedItemSlotArcScore {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (g : Fin m) (s : SpernerSignedSlot n (m / n)) : ℚ :=
  alpha s.1 * v s.1 g +
    eps * (((m / n + 1 : ℕ) : ℚ) - (s.2.2.val : ℚ)) *
      spernerRecordedSignedMagnitude sign price g

/-- The fixed-sign assignment-flow dual after eliminating the zero-cost
source, slot-to-agent, and agent-to-sink arc potentials. -/
structure SpernerRecordedSlotDual (n m : ℕ) where
  itemPotential : Fin m → ℚ
  slotCapacity : SpernerSignedSlot n (m / n) → ℚ
  agentUpper : Fin n → ℚ
  agentLower : Fin n → ℚ

/-- Closed dual halfspaces for all item-to-slot arcs permitted by the fixed
sign pattern. Item potentials are free; the capacity/quota multipliers are
nonnegative. Every row is affine in weights, prices, and dual variables. -/
def SpernerRecordedSlotDual.Feasible {n m : ℕ}
    (D : SpernerRecordedSlotDual n m)
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool) : Prop :=
  (∀ s, 0 ≤ D.slotCapacity s) ∧
  (∀ i, 0 ≤ D.agentUpper i ∧ 0 ≤ D.agentLower i) ∧
  (∀ g s, s.2.1 = sign g →
    spernerRecordedItemSlotArcScore v alpha price eps sign g s ≤
      D.itemPotential g + D.slotCapacity s +
        D.agentUpper s.1 - D.agentLower s.1)

/-- Dual bound for one copy of each item, each unit slot, and the agent's
`r`/`r+1` quotas. -/
def spernerRecordedSlotDualObjective {n m : ℕ}
    (D : SpernerRecordedSlotDual n m) : ℚ :=
  (∑ g : Fin m, D.itemPotential g) +
    (∑ s : SpernerSignedSlot n (m / n), D.slotCapacity s) +
      ∑ i : Fin n,
        (((m / n + 1 : ℕ) : ℚ) * D.agentUpper i -
          ((m / n : ℕ) : ℚ) * D.agentLower i)

/-- The assignment score is the sum of its selected item-slot edge scores. -/
theorem spernerRecordedSlotScore_eq_selectedArcSum {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (S : SpernerSignedSlotAssignment n m) :
    spernerRecordedSlotScore v alpha price eps sign S =
      ∑ g : Fin m,
        spernerRecordedItemSlotArcScore v alpha price eps sign g (S.slot g) := by
  rfl

/-- A balanced allocation satisfies the lower and upper flow quotas,
including the exactly divisible case. -/
theorem spernerRecordedSlot_bundle_card_bounds {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m) (sign : Fin m → Bool)
    (hS : S.FeasibleForSign sign) (i : Fin n) :
    m / n ≤ (bundle S.allocation i).card ∧
      (bundle S.allocation i).card ≤ m / n + 1 := by
  rcases hS.2.2 i with h | h
  · constructor <;> omega
  · have hupper : upperSize n m ≤ m / n + 1 := by
      unfold upperSize
      split_ifs <;> omega
    have hlower : m / n ≤ upperSize n m := by
      unfold upperSize
      split_ifs <;> omega
    constructor <;> omega

/-- Grouping an itemwise agent value by allocation fibers multiplies it by
the cardinality of each bundle. -/
theorem spernerRecordedSlot_agentFiber_sum {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m) (f : Fin n → ℚ) :
    (∑ g : Fin m, f (S.allocation g)) =
      ∑ i : Fin n, ((bundle S.allocation i).card : ℚ) * f i := by
  classical
  calc
    (∑ g : Fin m, f (S.allocation g)) =
      ∑ i : Fin n, ∑ g ∈ bundle S.allocation i,
        f (S.allocation g) := by
          simpa only [bundle] using
            (Finset.sum_fiberwise (Finset.univ : Finset (Fin m))
              S.allocation (fun g => f (S.allocation g))).symm
    _ = ∑ i : Fin n, ∑ g ∈ bundle S.allocation i, f i := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro g hg
      have hi : S.allocation g = i := (Finset.mem_filter.mp hg).2
      rw [hi]
    _ = ∑ i : Fin n, ((bundle S.allocation i).card : ℚ) * f i := by
      simp only [Finset.sum_const, nsmul_eq_mul]

/-- Unit slot capacities bound the sum of nonnegative slot multipliers
along an injective integral assignment. -/
theorem spernerRecordedSlot_capacity_sum_le {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (hinj : Function.Injective S.slot)
    (μ : SpernerSignedSlot n (m / n) → ℚ)
    (hμ : ∀ s, 0 ≤ μ s) :
    (∑ g : Fin m, μ (S.slot g)) ≤
      ∑ s : SpernerSignedSlot n (m / n), μ s := by
  classical
  calc
    (∑ g : Fin m, μ (S.slot g)) =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).image S.slot, μ s := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    _ ≤ ∑ s : SpernerSignedSlot n (m / n), μ s := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun s _ _ => hμ s)

/-- Every feasible integral fixed-sign slotting is bounded by the feasible
dual objective. This proves the weak-duality part of the manuscript's
maximum-cost-flow certificate without a computational optimizer assumption. -/
theorem spernerRecordedSlot_dual_weak {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (D : SpernerRecordedSlotDual n m)
    (hD : D.Feasible v alpha price eps sign)
    (S : SpernerSignedSlotAssignment n m)
    (hS : S.FeasibleForSign sign) :
    spernerRecordedSlotScore v alpha price eps sign S ≤
      spernerRecordedSlotDualObjective D := by
  have hedge :
      (∑ g : Fin m,
        spernerRecordedItemSlotArcScore v alpha price eps sign g (S.slot g)) ≤
      ∑ g : Fin m,
        (D.itemPotential g + D.slotCapacity (S.slot g) +
          D.agentUpper (S.allocation g) - D.agentLower (S.allocation g)) := by
    apply Finset.sum_le_sum
    intro g _
    simpa only [SpernerSignedSlotAssignment.allocation] using
      (hD.2.2 g (S.slot g) (hS.2.1 g))
  have hslot :
      (∑ g : Fin m, D.slotCapacity (S.slot g)) ≤
        ∑ s : SpernerSignedSlot n (m / n), D.slotCapacity s :=
    spernerRecordedSlot_capacity_sum_le S hS.1 D.slotCapacity hD.1
  have hupper :
      (∑ g : Fin m, D.agentUpper (S.allocation g)) ≤
        ∑ i : Fin n,
          (((m / n + 1 : ℕ) : ℚ) * D.agentUpper i) := by
    rw [spernerRecordedSlot_agentFiber_sum]
    apply Finset.sum_le_sum
    intro i _
    have hcard := (spernerRecordedSlot_bundle_card_bounds S sign hS i).2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hD.2.1 i).1
  have hlower :
      (∑ i : Fin n,
        (((m / n : ℕ) : ℚ) * D.agentLower i)) ≤
      ∑ g : Fin m, D.agentLower (S.allocation g) := by
    rw [spernerRecordedSlot_agentFiber_sum]
    apply Finset.sum_le_sum
    intro i _
    have hcard := (spernerRecordedSlot_bundle_card_bounds S sign hS i).1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hD.2.1 i).2
  rw [spernerRecordedSlotScore_eq_selectedArcSum]
  unfold spernerRecordedSlotDualObjective
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hedge ⊢
  linarith

/-- A fixed assignment and a rational dual equality witness define the
closed polyhedral region used for the cell's score-maximizing allocation.
The fixed `sign` and `S` are discrete data; all varying price, weight, and
dual rows are weak rational affine inequalities/equalities. -/
def SpernerRecordedSlotDualWitnessRegion {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (eps : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (alpha : Fin n → ℚ) (price : Fin m → ℚ)
    (D : SpernerRecordedSlotDual n m) : Prop :=
  SpernerRecordedSignCompatible sign price ∧
    S.FeasibleForSign sign ∧
      D.Feasible v alpha price eps sign ∧
        spernerRecordedSlotDualObjective D =
          spernerRecordedSlotScore v alpha price eps sign S

/-- A feasible exact primal-dual equality witness makes its fixed
assignment optimal among every fixed-sign integral slotting. -/
theorem spernerRecordedSlotDualWitness_max {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (eps : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (alpha : Fin n → ℚ) (price : Fin m → ℚ)
    (D : SpernerRecordedSlotDual n m)
    (h : SpernerRecordedSlotDualWitnessRegion
      v eps sign S alpha price D) :
    ∀ T : SpernerSignedSlotAssignment n m,
      T.FeasibleForSign sign →
        spernerRecordedSlotScore v alpha price eps sign T ≤
          spernerRecordedSlotScore v alpha price eps sign S := by
  intro T hT
  calc
    spernerRecordedSlotScore v alpha price eps sign T ≤
        spernerRecordedSlotDualObjective D :=
      spernerRecordedSlot_dual_weak
        v alpha price eps sign D h.2.2.1 T hT
    _ = spernerRecordedSlotScore v alpha price eps sign S := h.2.2.2

/-- Under nonnegative perturbation, the closed dual region certifies the
manuscript's balanced-score maximum, including zero-price sign ties. -/
theorem spernerRecordedSlotDualWitness_scoreMax {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (eps : ℚ) (heps : 0 ≤ eps)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (alpha : Fin n → ℚ) (price : Fin m → ℚ)
    (D : SpernerRecordedSlotDual n m)
    (h : SpernerRecordedSlotDualWitnessRegion
      v eps sign S alpha price D) :
    FairDivision.Optimization.IsScoreMax
      (fun i g => (v i g : ℝ))
      (fun i => (alpha i : ℝ)) (fun g => (price g : ℝ))
      (eps : ℝ) S.allocation := by
  exact spernerRecordedSlot_affineMax_implies_scoreMax
    v alpha price eps heps sign h.1 S h.2.1
    (spernerRecordedSlotDualWitness_max
      v eps sign S alpha price D h)

end FairDivision.FE
