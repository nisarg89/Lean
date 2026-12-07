import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotExtendedFlowEquiv
import FairDivision.Computation.Optimization.Convexity.IntegerLowerBoundShift

/-!
# Integer lower-bound shift for the signed-slot network

The manuscript's five-arc circulation has lower amount `m` on the return
arc, lower amount `m / n` on every agent-to-sink arc, and zero lower amount
elsewhere. The residual capacities are zero on the return arc, one on
agent-to-sink and the ordinary unit arcs, and zero on sign-forbidden
item-to-slot arcs. Source conservation and the fixed return amount force
every source-to-item arc to carry its full unit capacity.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Integer lower amounts on the five manuscript arc classes. -/
def spernerSlotLower (n m : ℕ) : SpernerSlotArc n m → ℤ
  | .sourceItem _ => 0
  | .itemSlot _ _ => 0
  | .slotAgent _ => 0
  | .agentSink _ => ((m / n : ℕ) : ℤ)
  | .sinkSource => m

/-- Residual capacities after subtracting the integer lower amounts. -/
def spernerSlotResidualCapacity {n m : ℕ}
    (sign : Fin m → Bool) : SpernerSlotArc n m → ℕ
  | .sourceItem _ => 1
  | .itemSlot g s => if s.2.1 = sign g then 1 else 0
  | .slotAgent _ => 1
  | .agentSink _ => 1
  | .sinkSource => 0

/-- Integer residual supplies created by the lower amounts. -/
def spernerSlotResidualSupply (n m : ℕ) : SpernerSlotVertex n m → ℤ :=
  integerLowerBoundResidualSupply
    SpernerSlotArc.tail SpernerSlotArc.head (spernerSlotLower n m)

/-- The residual arc flow of a rational signed-slot circulation. -/
def spernerSlotResidualOfFlow {n m : ℕ}
    (F : SpernerRationalSlotFlow n m) : SpernerRationalSlotFlow n m :=
  integerLowerBoundResidualFlow (spernerSlotLower n m) F

/-- Exact feasibility correspondence between the signed-slot circulation
and a bounded rational flow with integer capacities and supplies. -/
theorem spernerRationalSlotFlow_feasible_iff_residual {n m : ℕ}
    (sign : Fin m → Bool) (F : SpernerRationalSlotFlow n m) :
    F.FeasibleForSign sign ↔
      BoundedRationalFlowFeasible
        SpernerSlotArc.tail SpernerSlotArc.head
        (spernerSlotResidualSupply n m)
        (spernerSlotResidualCapacity sign)
        (spernerSlotResidualOfFlow F) := by
  classical
  calc
    F.FeasibleForSign sign ↔
        IntegerLowerBoundCirculationFeasible
          SpernerSlotArc.tail SpernerSlotArc.head
          (spernerSlotLower n m)
          (spernerSlotResidualCapacity sign) F := by
      constructor
      · rintro ⟨hcon, hnonneg, hsource, hitem,
          hslot, hagent, hsink, hsign⟩
        refine ⟨?_, hcon⟩
        intro e
        cases e with
        | sourceItem g =>
            simp [spernerSlotLower, spernerSlotResidualCapacity,
              hsource g]
        | itemSlot g s =>
            by_cases hmatch : s.2.1 = sign g
            · constructor
              · simpa [spernerSlotLower] using hnonneg (.itemSlot g s)
              · simpa [spernerSlotLower,
                  spernerSlotResidualCapacity, hmatch] using hitem g s
            · simp [spernerSlotLower, spernerSlotResidualCapacity,
                hmatch, hsign g s hmatch]
        | slotAgent s =>
            constructor
            · simpa [spernerSlotLower] using hnonneg (.slotAgent s)
            · simpa [spernerSlotLower,
                spernerSlotResidualCapacity] using hslot s
        | agentSink i =>
            change ((m / n : ℕ) : ℚ) ≤ F (.agentSink i) ∧
              F (.agentSink i) ≤ ((m / n : ℕ) : ℚ) + 1
            simpa only [Nat.cast_add, Nat.cast_one] using hagent i
        | sinkSource =>
            simp [spernerSlotLower, spernerSlotResidualCapacity, hsink]
      · rintro ⟨hbound, hcon⟩
        have hsink : F .sinkSource = (m : ℚ) := by
          have hb := hbound (.sinkSource)
          have hb' : (m : ℚ) ≤ F .sinkSource ∧
              F .sinkSource ≤ (m : ℚ) := by
            simpa [spernerSlotLower,
              spernerSlotResidualCapacity] using hb
          exact le_antisymm hb'.2 hb'.1
        have hsourceUpper (g : Fin m) : F (.sourceItem g) ≤ 1 := by
          simpa [spernerSlotLower,
            spernerSlotResidualCapacity] using
              (hbound (.sourceItem g)).2
        have hsourceTotal :
            (∑ g : Fin m, F (.sourceItem g)) = (m : ℚ) := by
          have hlocal :=
            (spernerRationalSlotFlow_conserved_iff_local F).mp hcon
          calc
            (∑ g : Fin m, F (.sourceItem g)) = F .sinkSource :=
              hlocal.1.symm
            _ = (m : ℚ) := hsink
        have hdeficit :
            (∑ g : Fin m, ((1 : ℚ) - F (.sourceItem g))) = 0 := by
          rw [Finset.sum_sub_distrib]
          simp [hsourceTotal]
        have hsource (g : Fin m) : F (.sourceItem g) = 1 := by
          have hnonneg : ∀ g ∈ (Finset.univ : Finset (Fin m)),
              0 ≤ (1 : ℚ) - F (.sourceItem g) := by
            intro g _
            linarith [hsourceUpper g]
          have hg :=
            (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
              hdeficit g (Finset.mem_univ g)
          linarith
        refine ⟨hcon, ?_, hsource, ?_, ?_, ?_, hsink, ?_⟩
        · intro e
          have hlo := (hbound e).1
          cases e with
          | sourceItem g =>
              simpa [spernerSlotLower] using hlo
          | itemSlot g s =>
              simpa [spernerSlotLower] using hlo
          | slotAgent s =>
              simpa [spernerSlotLower] using hlo
          | agentSink i =>
              have hfloor : (0 : ℚ) ≤ ((m / n : ℕ) : ℚ) := by positivity
              have hlo' : ((m / n : ℕ) : ℚ) ≤ F (.agentSink i) := by
                change ((m / n : ℕ) : ℚ) ≤ F (.agentSink i) at hlo
                exact hlo
              exact hfloor.trans hlo'
          | sinkSource =>
              rw [hsink]
              positivity
        · intro g s
          have hhi := (hbound (.itemSlot g s)).2
          by_cases hmatch : s.2.1 = sign g
          · simpa [spernerSlotLower,
              spernerSlotResidualCapacity, hmatch] using hhi
          · have hzero : F (.itemSlot g s) ≤ 0 := by
              simpa [spernerSlotLower,
                spernerSlotResidualCapacity, hmatch] using hhi
            linarith
        · intro s
          simpa [spernerSlotLower,
            spernerSlotResidualCapacity] using
              (hbound (.slotAgent s)).2
        · intro i
          have hb := hbound (.agentSink i)
          change ((m / n : ℕ) : ℚ) ≤ F (.agentSink i) ∧
            F (.agentSink i) ≤ ((m / n : ℕ) : ℚ) + 1 at hb
          simpa only [Nat.cast_add, Nat.cast_one] using hb
        · intro g s hbad
          have hb := hbound (.itemSlot g s)
          have hlo : (0 : ℚ) ≤ F (.itemSlot g s) := by
            simpa [spernerSlotLower] using hb.1
          have hhi : F (.itemSlot g s) ≤ 0 := by
            simpa [spernerSlotLower,
              spernerSlotResidualCapacity, hbad] using hb.2
          exact le_antisymm hhi hlo
    _ ↔ _ := by
      simpa [spernerSlotResidualSupply,
        spernerSlotResidualOfFlow] using
        (integerLowerBoundCirculation_iff_boundedFlow
          SpernerSlotArc.tail SpernerSlotArc.head
          (spernerSlotLower n m)
          (spernerSlotResidualCapacity sign) F)

/-- Only item-to-slot arcs carry the compact LP's minimization cost. -/
def spernerSlotResidualCost {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool) :
    SpernerSlotArc n m → ℚ
  | .itemSlot g s => spernerRecordedSlotLPCost v alpha price eps sign (g, s)
  | _ => 0

/-- Lower-bound shifting preserves the item-to-slot objective exactly:
all positive lower amounts occur on zero-cost arcs. -/
theorem spernerSlotResidualCost_shift {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (F : SpernerRationalSlotFlow n m) :
    boundedFlowObjective
      (spernerSlotResidualCost v alpha price eps sign)
      (spernerSlotResidualOfFlow F) =
    boundedFlowObjective
      (spernerSlotResidualCost v alpha price eps sign) F := by
  unfold boundedFlowObjective
  apply Finset.sum_congr rfl
  intro e _
  cases e <;> simp [spernerSlotResidualCost,
    spernerSlotResidualOfFlow, integerLowerBoundResidualFlow,
    spernerSlotLower]

end FairDivision.FE
