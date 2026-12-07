import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotNetwork
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Decoding an integral signed-slot circulation

A unit of natural-number outflow from each item selects exactly one signed
slot. Slot throughput at most one makes the selected map injective. Agent
conservation and the total return flow recover the balanced bundle sizes.
This is a mathematical decoding theorem, not an optimization algorithm.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A unit row of an integral flow is the indicator of one slot. This uses
Mathlib's finite-function/finitely-supported-function equivalence and its
`sum_eq_one_iff` theorem. -/
theorem spernerIntegralFlow_itemSlot_indicator {n m : ℕ}
    (p : Fin m → ℚ) (F : SpernerIntegralSlotFlow n m)
    (hF : F.Feasible p) (g : Fin m) :
    ∃ s : SpernerSignedSlot n (m / n),
      ∀ t : SpernerSignedSlot n (m / n),
        F.itemSlot g t = if s = t then 1 else 0 := by
  classical
  have hrow :
      (∑ t : SpernerSignedSlot n (m / n), F.itemSlot g t) = 1 :=
    (hF.1.2.1 g).symm.trans (hF.2.1 g)
  let d : SpernerSignedSlot n (m / n) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (F.itemSlot g)
  have hd : d.sum (fun _ k => k) = 1 := by
    change ((Finsupp.equivFunOnFinite.symm (F.itemSlot g)).sum
      (fun _ k => k)) = 1
    rw [Finsupp.equivFunOnFinite_symm_sum]
    exact hrow
  obtain ⟨s, hs⟩ := (Finsupp.sum_eq_one_iff d).mp hd
  refine ⟨s, ?_⟩
  intro t
  have ht := congrArg
    (fun e : SpernerSignedSlot n (m / n) →₀ ℕ => e t) hs
  simpa [d, Finsupp.single_apply] using ht

/-- The unique selected slot of each item in a feasible integral flow. -/
noncomputable def spernerAssignmentOfIntegralFlow {n m : ℕ}
    (p : Fin m → ℚ) (F : SpernerIntegralSlotFlow n m)
    (hF : F.Feasible p) : SpernerSignedSlotAssignment n m :=
  ⟨fun g => Classical.choose (spernerIntegralFlow_itemSlot_indicator p F hF g)⟩

/-- Every item-to-slot arc amount is the indicator of the decoded map. -/
theorem spernerIntegralFlow_itemSlot_eq_decoded {n m : ℕ}
    (p : Fin m → ℚ) (F : SpernerIntegralSlotFlow n m)
    (hF : F.Feasible p) (g : Fin m)
    (s : SpernerSignedSlot n (m / n)) :
    F.itemSlot g s =
      if (spernerAssignmentOfIntegralFlow p F hF).slot g = s then 1 else 0 := by
  exact (Classical.choose_spec
    (spernerIntegralFlow_itemSlot_indicator p F hF g)) s

/-- Each occupied signed slot carries the cardinality of its decoded item
fiber; this is slot conservation plus the indicator-row identity. -/
theorem spernerIntegralFlow_slotAgent_eq_card {n m : ℕ}
    (p : Fin m → ℚ) (F : SpernerIntegralSlotFlow n m)
    (hF : F.Feasible p) (s : SpernerSignedSlot n (m / n)) :
    F.slotAgent s =
      ((Finset.univ : Finset (Fin m)).filter
        (fun g => (spernerAssignmentOfIntegralFlow p F hF).slot g = s)).card := by
  classical
  calc
    F.slotAgent s = ∑ g : Fin m, F.itemSlot g s := hF.1.2.2.1 s
    _ = ∑ g : Fin m,
          if (spernerAssignmentOfIntegralFlow p F hF).slot g = s then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro g _
      exact spernerIntegralFlow_itemSlot_eq_decoded p F hF g s
    _ = ((Finset.univ : Finset (Fin m)).filter
          (fun g => (spernerAssignmentOfIntegralFlow p F hF).slot g = s)).card := by
      simpa using (Finset.card_filter
        (fun g : Fin m => (spernerAssignmentOfIntegralFlow p F hF).slot g = s)
        (Finset.univ : Finset (Fin m))).symm

/-- The agent-to-sink flow equals the size of the decoded bundle. -/
theorem spernerIntegralFlow_agentSink_eq_bundle_card {n m : ℕ}
    (p : Fin m → ℚ) (F : SpernerIntegralSlotFlow n m)
    (hF : F.Feasible p) (i : Fin n) :
    F.agentSink i =
      (bundle (spernerAssignmentOfIntegralFlow p F hF).allocation i).card := by
  classical
  let T : Finset (SpernerSignedSlot n (m / n)) :=
    Finset.univ.filter (fun s => s.1 = i)
  calc
    F.agentSink i = ∑ s ∈ T, F.slotAgent s := hF.1.2.2.2.1 i
    _ = ∑ s ∈ T,
          ((Finset.univ : Finset (Fin m)).filter
            (fun g => (spernerAssignmentOfIntegralFlow p F hF).slot g = s)).card := by
      apply Finset.sum_congr rfl
      intro s _
      exact spernerIntegralFlow_slotAgent_eq_card p F hF s
    _ = ((Finset.univ : Finset (Fin m)).filter
          (fun g => (spernerAssignmentOfIntegralFlow p F hF).slot g ∈ T)).card := by
      exact Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ = (bundle (spernerAssignmentOfIntegralFlow p F hF).allocation i).card := by
      simp [T, bundle, SpernerSignedSlotAssignment.allocation]
      rfl

/-- Unit signed-slot capacity makes the decoded assignment injective. -/
theorem spernerAssignmentOfIntegralFlow_injective {n m : ℕ}
    (p : Fin m → ℚ) (F : SpernerIntegralSlotFlow n m)
    (hF : F.Feasible p) :
    Function.Injective (spernerAssignmentOfIntegralFlow p F hF).slot := by
  classical
  intro g h hgh
  let s := (spernerAssignmentOfIntegralFlow p F hF).slot g
  have hsum : (∑ k : Fin m, F.itemSlot k s) ≤ 1 := by
    rw [← hF.1.2.2.1 s]
    exact hF.2.2.2.1 s
  have hg : F.itemSlot g s ≠ 0 := by
    rw [spernerIntegralFlow_itemSlot_eq_decoded p F hF g s]
    simp [s]
  have hh : F.itemSlot h s ≠ 0 := by
    rw [spernerIntegralFlow_itemSlot_eq_decoded p F hF h s]
    simp [s, hgh]
  exact ((Finset.sum_le_one_iff.mp hsum)
    g h (Finset.mem_univ g) (Finset.mem_univ h) hg hh).1

/-- A decoded item uses exactly its selected rational-price sign. -/
theorem spernerAssignmentOfIntegralFlow_sign {n m : ℕ}
    (p : Fin m → ℚ) (F : SpernerIntegralSlotFlow n m)
    (hF : F.Feasible p) (g : Fin m) :
    ((spernerAssignmentOfIntegralFlow p F hF).slot g).2.1 =
      spernerPriceSign p g := by
  classical
  by_contra hsign
  have hzero := hF.2.2.2.2.2.2 g
    ((spernerAssignmentOfIntegralFlow p F hF).slot g) hsign
  have hone :
      F.itemSlot g ((spernerAssignmentOfIntegralFlow p F hF).slot g) = 1 := by
    rw [spernerIntegralFlow_itemSlot_eq_decoded p F hF g]
    simp
  omega

/-- The decoded agent counts obey the original balanced-allocation predicate.
When `m % n = 0`, total flow and every lower quota force all agents to have
exactly `m / n` items. -/
theorem spernerAssignmentOfIntegralFlow_balanced {n m : ℕ}
    (p : Fin m → ℚ) (F : SpernerIntegralSlotFlow n m)
    (hF : F.Feasible p) :
    IsBalanced (spernerAssignmentOfIntegralFlow p F hF).allocation := by
  classical
  intro i
  have hcount := spernerIntegralFlow_agentSink_eq_bundle_card p F hF i
  rw [← hcount]
  by_cases hmod : m % n = 0
  · have hdiv : n * (m / n) = m := by
      simpa [hmod] using (Nat.mod_add_div m n)
    have hsum :
        (∑ j : Fin n, m / n) = (∑ j : Fin n, F.agentSink j) := by
      calc
        (∑ j : Fin n, m / n) = m := by simp [hdiv]
        _ = F.sinkSource := (hF.2.2.2.2.2.1).symm
        _ = ∑ j : Fin n, F.agentSink j := (hF.1.2.2.2.2).symm
    have heq : m / n = F.agentSink i :=
      (Finset.sum_eq_sum_iff_of_le
        (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
          (hF.2.2.2.2.1 j).1)).mp hsum i (Finset.mem_univ i)
    exact Or.inl heq.symm
  · have hupper : upperSize n m = m / n + 1 := by
      simp [upperSize, hmod]
    rcases hF.2.2.2.2.1 i with ⟨hlower, hupperBound⟩
    have hdisj : F.agentSink i = m / n ∨
        F.agentSink i = m / n + 1 := by omega
    rcases hdisj with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [hupper] using h)

/-- Every feasible integral circulation decodes to a feasible signed-slot
assignment with precisely the same rational score. -/
theorem spernerAssignmentOfIntegralFlow_feasible {n m : ℕ}
    (p : Fin m → ℚ) (F : SpernerIntegralSlotFlow n m)
    (hF : F.Feasible p) :
    (spernerAssignmentOfIntegralFlow p F hF).Feasible p := by
  exact ⟨spernerAssignmentOfIntegralFlow_injective p F hF,
    spernerAssignmentOfIntegralFlow_sign p F hF,
    spernerAssignmentOfIntegralFlow_balanced p F hF⟩

/-- Decoding preserves the entire maximum-cost-flow objective. -/
theorem spernerAssignmentOfIntegralFlow_cost {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ)
    (F : SpernerIntegralSlotFlow n m) (hF : F.Feasible p) :
    spernerIntegralSlotFlowCost v alpha p eps F =
      spernerSignedSlotScore v alpha p eps
        (spernerAssignmentOfIntegralFlow p F hF) := by
  classical
  unfold spernerIntegralSlotFlowCost spernerSignedSlotScore
  simp_rw [spernerIntegralFlow_itemSlot_eq_decoded p F hF]
  simp [spernerItemSlotArcScore]

/-- Any assignment representing all item-to-slot amounts has the same slot
map as the decoded assignment. Thus the circulation determines its assignment
uniquely. -/
theorem spernerAssignmentOfIntegralFlow_unique_slots {n m : ℕ}
    (p : Fin m → ℚ) (F : SpernerIntegralSlotFlow n m)
    (hF : F.Feasible p) (S : SpernerSignedSlotAssignment n m)
    (hS : ∀ g : Fin m, ∀ s : SpernerSignedSlot n (m / n),
      F.itemSlot g s = if S.slot g = s then 1 else 0) :
    S.slot = (spernerAssignmentOfIntegralFlow p F hF).slot := by
  funext g
  let t := (spernerAssignmentOfIntegralFlow p F hF).slot g
  have hone : F.itemSlot g t = 1 := by
    rw [spernerIntegralFlow_itemSlot_eq_decoded p F hF g t]
    simp [t]
  by_contra hneq
  have hzero : F.itemSlot g t = 0 := by
    rw [hS g t]
    simp [t, hneq]
  omega

end FairDivision.FE
