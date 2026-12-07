import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRecordedSignLP

/-!
# Integral fixed-sign slot maps embed in the rational flow LP

The standard-form LP includes every item-slot edge; the forbidden-sign row
forces the flow on an incompatible edge to zero. An integral feasible slot
map gives a `0/1` rational vector. This module checks the exact LP rows and
score, supplying the primal-feasibility premise for rational strong duality.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The selected item-slot arcs of an integral assignment, as a rational
standard-form vector. -/
def spernerRecordedSlotLPOfAssignment {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (edge : SpernerRecordedSlotLPEdge n m) : ℚ :=
  if S.slot edge.1 = edge.2 then 1 else 0

/-- Summing any arc coefficient against the indicator vector selects one
signed slot per item. -/
theorem spernerRecordedSlotLPOfAssignment_sum {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (f : SpernerRecordedSlotLPEdge n m → ℚ) :
    (∑ edge : SpernerRecordedSlotLPEdge n m,
      f edge * spernerRecordedSlotLPOfAssignment S edge) =
      ∑ g : Fin m, f (g, S.slot g) := by
  classical
  simp [spernerRecordedSlotLPOfAssignment, Fintype.sum_prod_type]

/-- Counting the selected slots of an agent is counting its bundle. -/
theorem spernerRecordedSlotLPOfAssignment_agentCount {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m) (i : Fin n) :
    (∑ g : Fin m,
      if (S.slot g).1 = i then (1 : ℚ) else 0) =
        ((bundle S.allocation i).card : ℚ) := by
  classical
  change (∑ g : Fin m,
      if (S.slot g).1 = i then (1 : ℚ) else 0) =
    (((Finset.univ : Finset (Fin m)).filter
      (fun g => (S.slot g).1 = i)).card : ℚ)
  exact_mod_cast (Finset.card_filter
    (fun g : Fin m => (S.slot g).1 = i)
    (Finset.univ : Finset (Fin m))).symm

/-- Unit slot capacity follows from injectivity of the selected slot map. -/
theorem spernerRecordedSlotLPOfAssignment_slotCap {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (hinj : Function.Injective S.slot)
    (s : SpernerSignedSlot n (m / n)) :
    (∑ g : Fin m,
      if S.slot g = s then (1 : ℚ) else 0) ≤ 1 := by
  have hμ := spernerRecordedSlot_capacity_sum_le S hinj
    (fun t => if t = s then (1 : ℚ) else 0)
    (by intro t; split_ifs <;> norm_num)
  simpa using hμ

/-- An integral fixed-sign slot assignment is a feasible point of the
explicit rational standard-form LP. -/
theorem spernerRecordedSlotLPOfAssignment_feasible {n m : ℕ}
    (sign : Fin m → Bool)
    (S : SpernerSignedSlotAssignment n m)
    (hS : S.FeasibleForSign sign) :
    SpernerRecordedSlotLPFeasible sign
      (spernerRecordedSlotLPOfAssignment S) := by
  classical
  constructor
  · intro row
    change spernerRecordedSlotLPB row ≤
      ∑ edge : SpernerRecordedSlotLPEdge n m,
        spernerRecordedSlotLPA sign row edge *
          spernerRecordedSlotLPOfAssignment S edge
    rw [spernerRecordedSlotLPOfAssignment_sum]
    cases row with
    | itemLower g =>
        simp [spernerRecordedSlotLPB, spernerRecordedSlotLPA]
    | itemUpper g =>
        simp [spernerRecordedSlotLPB, spernerRecordedSlotLPA]
    | slotCapacity s =>
        have hcap := spernerRecordedSlotLPOfAssignment_slotCap S hS.1 s
        change (-1 : ℚ) ≤
          ∑ g : Fin m, if S.slot g = s then -1 else 0
        calc
          (-1 : ℚ) ≤
              -(∑ g : Fin m, if S.slot g = s then (1 : ℚ) else 0) :=
            neg_le_neg hcap
          _ = ∑ g : Fin m, if S.slot g = s then -1 else 0 := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro g hg
            split_ifs <;> norm_num
    | agentLower i =>
        have hcard := (spernerRecordedSlot_bundle_card_bounds S sign hS i).1
        have hcast : ((m / n : ℕ) : ℚ) ≤
            ((bundle S.allocation i).card : ℚ) := by exact_mod_cast hcard
        change ((m / n : ℕ) : ℚ) ≤
          ∑ g : Fin m, if (S.slot g).1 = i then (1 : ℚ) else 0
        rw [spernerRecordedSlotLPOfAssignment_agentCount]
        exact hcast
    | agentUpper i =>
        have hcard := (spernerRecordedSlot_bundle_card_bounds S sign hS i).2
        have hcast : ((bundle S.allocation i).card : ℚ) ≤
            ((m / n + 1 : ℕ) : ℚ) := by exact_mod_cast hcard
        change -((m / n + 1 : ℕ) : ℚ) ≤
          ∑ g : Fin m, if (S.slot g).1 = i then -1 else 0
        have hsum :
            (∑ g : Fin m, if (S.slot g).1 = i then (-1 : ℚ) else 0) =
              -((bundle S.allocation i).card : ℚ) := by
          calc
            _ = -(∑ g : Fin m,
                if (S.slot g).1 = i then (1 : ℚ) else 0) := by
                  rw [← Finset.sum_neg_distrib]
                  apply Finset.sum_congr rfl
                  intro g hg
                  split_ifs <;> norm_num
            _ = -((bundle S.allocation i).card : ℚ) :=
              congrArg Neg.neg
                (spernerRecordedSlotLPOfAssignment_agentCount S i)
        rw [hsum]
        exact neg_le_neg hcast
    | forbidSign e =>
        by_cases hallowed : e.2.2.1 = sign e.1
        · simp [spernerRecordedSlotLPB, spernerRecordedSlotLPA, hallowed]
        · have hselected : S.slot e.1 ≠ e.2 := by
            intro heq
            have hs := hS.2.1 e.1
            rw [heq] at hs
            exact hallowed hs
          have hzero (g : Fin m) : (g, S.slot g) ≠ e := by
            intro heq
            have hg : g = e.1 := congrArg Prod.fst heq
            subst g
            exact hselected (congrArg Prod.snd heq)
          simp [spernerRecordedSlotLPB, spernerRecordedSlotLPA,
            hallowed, hzero]
  · intro edge
    unfold spernerRecordedSlotLPOfAssignment
    split_ifs <;> norm_num

/-- The integral LP point has exactly the negative of the fixed-sign slot
score as its standard-form objective. -/
theorem spernerRecordedSlotLPOfAssignment_cost {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (S : SpernerSignedSlotAssignment n m) :
    (∑ edge : SpernerRecordedSlotLPEdge n m,
      spernerRecordedSlotLPCost v alpha price eps sign edge *
        spernerRecordedSlotLPOfAssignment S edge) =
      -spernerRecordedSlotScore v alpha price eps sign S := by
  rw [spernerRecordedSlotLPOfAssignment_sum,
    spernerRecordedSlotScore_eq_selectedArcSum]
  simp [spernerRecordedSlotLPCost, Finset.sum_neg_distrib]

/-- The primal-feasibility hypothesis of rational strong duality is
provided by every fixed-sign feasible integral slotting. -/
theorem exists_spernerRecordedSlotLP_primal {n m : ℕ}
    (sign : Fin m → Bool)
    (S : SpernerSignedSlotAssignment n m)
    (hS : S.FeasibleForSign sign) :
    ∃ x : SpernerRecordedSlotLPEdge n m → ℚ,
      SpernerRecordedSlotLPFeasible sign x :=
  ⟨spernerRecordedSlotLPOfAssignment S,
    spernerRecordedSlotLPOfAssignment_feasible sign S hS⟩

end FairDivision.FE
