import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotFlow

/-!
# Finite network for the manuscript's signed-slot optimization

The five arc classes are source-to-item, item-to-signed-slot,
signed-slot-to-agent, agent-to-sink, and sink-to-source. Natural-number
arc amounts encode integral flows. The equations in `Conserved` are exactly
flow conservation at those five vertex classes. The lower bound on each
agent-to-sink arc is `m / n`; its upper bound is `m / n + 1`.

This module proves the forward encoding of a feasible signed-slot assignment.
The converse integral-flow decoding, max-cost algorithm, and bit-runtime bound
are separate obligations. In particular, this file gives no polynomial-time
claim.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Vertices of the finite directed network in manuscript Section 4. -/
inductive SpernerSlotVertex (n m : ℕ) where
  | source
  | item (g : Fin m)
  | signedSlot (s : SpernerSignedSlot n (m / n))
  | agent (i : Fin n)
  | sink
  deriving DecidableEq, Fintype

/-- The five classes of directed arcs. The item-to-slot class includes all
pairs; price-sign compatibility is enforced by a zero-flow constraint. -/
inductive SpernerSlotArc (n m : ℕ) where
  | sourceItem (g : Fin m)
  | itemSlot (g : Fin m) (s : SpernerSignedSlot n (m / n))
  | slotAgent (s : SpernerSignedSlot n (m / n))
  | agentSink (i : Fin n)
  | sinkSource
  deriving DecidableEq, Fintype

/-- Tail of a directed signed-slot arc. -/
def SpernerSlotArc.tail {n m : ℕ} :
    SpernerSlotArc n m → SpernerSlotVertex n m
  | .sourceItem _ => .source
  | .itemSlot g _ => .item g
  | .slotAgent s => .signedSlot s
  | .agentSink i => .agent i
  | .sinkSource => .sink

/-- Head of a directed signed-slot arc. -/
def SpernerSlotArc.head {n m : ℕ} :
    SpernerSlotArc n m → SpernerSlotVertex n m
  | .sourceItem g => .item g
  | .itemSlot _ s => .signedSlot s
  | .slotAgent s => .agent s.1
  | .agentSink _ => .sink
  | .sinkSource => .source

/-- Integral amounts on the manuscript's five arc classes. -/
structure SpernerIntegralSlotFlow (n m : ℕ) where
  sourceItem : Fin m → ℕ
  itemSlot : Fin m → SpernerSignedSlot n (m / n) → ℕ
  slotAgent : SpernerSignedSlot n (m / n) → ℕ
  agentSink : Fin n → ℕ
  sinkSource : ℕ

/-- Arc amount in the explicit edge type. -/
def SpernerIntegralSlotFlow.amount {n m : ℕ}
    (F : SpernerIntegralSlotFlow n m) : SpernerSlotArc n m → ℕ
  | .sourceItem g => F.sourceItem g
  | .itemSlot g s => F.itemSlot g s
  | .slotAgent s => F.slotAgent s
  | .agentSink i => F.agentSink i
  | .sinkSource => F.sinkSource

/-- The incidence equations at source, every item, every signed slot, every
agent, and sink, in that order. -/
def SpernerIntegralSlotFlow.Conserved {n m : ℕ}
    (F : SpernerIntegralSlotFlow n m) : Prop :=
  F.sinkSource = (∑ g : Fin m, F.sourceItem g) ∧
  (∀ g : Fin m,
    F.sourceItem g = (∑ s : SpernerSignedSlot n (m / n), F.itemSlot g s)) ∧
  (∀ s : SpernerSignedSlot n (m / n),
    F.slotAgent s = (∑ g : Fin m, F.itemSlot g s)) ∧
  (∀ i : Fin n,
    F.agentSink i =
      (∑ s ∈ (Finset.univ.filter
        (fun s : SpernerSignedSlot n (m / n) => s.1 = i)), F.slotAgent s)) ∧
  (∑ i : Fin n, F.agentSink i) = F.sinkSource

/-- Integral capacity and quota constraints, plus the sign restriction.
Conservation is included so that feasibility refers to an actual flow. -/
def SpernerIntegralSlotFlow.Feasible {n m : ℕ}
    (p : Fin m → ℚ) (F : SpernerIntegralSlotFlow n m) : Prop :=
  F.Conserved ∧
  (∀ g : Fin m, F.sourceItem g = 1) ∧
  (∀ g : Fin m, ∀ s : SpernerSignedSlot n (m / n), F.itemSlot g s ≤ 1) ∧
  (∀ s : SpernerSignedSlot n (m / n), F.slotAgent s ≤ 1) ∧
  (∀ i : Fin n, m / n ≤ F.agentSink i ∧ F.agentSink i ≤ m / n + 1) ∧
  F.sinkSource = m ∧
  (∀ g : Fin m, ∀ s : SpernerSignedSlot n (m / n),
    s.2.1 ≠ spernerPriceSign p g → F.itemSlot g s = 0)

/-- The rational score on an item-to-slot arc. The other four arc classes
have score zero. -/
def spernerItemSlotArcScore {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ)
    (g : Fin m) (s : SpernerSignedSlot n (m / n)) : ℚ :=
  alpha s.1 * v s.1 g +
    eps * (((m / n + 1 : ℕ) : ℚ) - (s.2.2.val : ℚ)) *
      spernerSignedMagnitude p g

/-- Total maximum-cost-flow objective. -/
def spernerIntegralSlotFlowCost {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ)
    (F : SpernerIntegralSlotFlow n m) : ℚ :=
  ∑ g : Fin m, ∑ s : SpernerSignedSlot n (m / n),
    (F.itemSlot g s : ℚ) * spernerItemSlotArcScore v alpha p eps g s

/-- Select precisely the assignment arcs, send their unit flow through
occupied slots and agents, and close the circulation through sink to source. -/
def spernerIntegralFlowOfAssignment {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m) :
    SpernerIntegralSlotFlow n m where
  sourceItem := fun _ => 1
  itemSlot := fun g s => if S.slot g = s then 1 else 0
  slotAgent := fun s =>
    ((Finset.univ : Finset (Fin m)).filter (fun g => S.slot g = s)).card
  agentSink := fun i => (bundle S.allocation i).card
  sinkSource := m

/-- Conservation at all five vertex classes for the assignment circulation. -/
theorem spernerIntegralFlowOfAssignment_conserved {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m) :
    (spernerIntegralFlowOfAssignment S).Conserved := by
  classical
  constructor
  · simp [spernerIntegralFlowOfAssignment]
  constructor
  · intro g
    simp [spernerIntegralFlowOfAssignment]
  constructor
  · intro s
    change ((Finset.univ : Finset (Fin m)).filter
      (fun g => S.slot g = s)).card =
      (∑ g : Fin m, if S.slot g = s then 1 else 0)
    exact Finset.card_filter (fun g : Fin m => S.slot g = s)
      (Finset.univ : Finset (Fin m))
  constructor
  · intro i
    change (bundle S.allocation i).card =
      ∑ s ∈ (Finset.univ.filter
        (fun s : SpernerSignedSlot n (m / n) => s.1 = i)),
          ((Finset.univ : Finset (Fin m)).filter
            (fun g => S.slot g = s)).card
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp [bundle, SpernerSignedSlotAssignment.allocation]
    rfl
  · change (∑ i : Fin n, (bundle S.allocation i).card) = m
    simpa [bundle] using
      (Finset.sum_card_fiberwise_eq_card_filter
        (s := (Finset.univ : Finset (Fin m)))
        (t := (Finset.univ : Finset (Fin n)))
        (g := S.allocation))

/-- A feasible signed-slot assignment produces an integral circulation with
unit item and slot capacities, the exact price sign, and the agent quotas. -/
theorem spernerIntegralFlowOfAssignment_feasible {n m : ℕ}
    (p : Fin m → ℚ) (S : SpernerSignedSlotAssignment n m)
    (hS : S.Feasible p) :
    (spernerIntegralFlowOfAssignment S).Feasible p := by
  classical
  refine ⟨spernerIntegralFlowOfAssignment_conserved S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    rfl
  · intro g s
    by_cases h : S.slot g = s <;> simp [spernerIntegralFlowOfAssignment, h]
  · intro s
    change ((Finset.univ : Finset (Fin m)).filter
      (fun g => S.slot g = s)).card ≤ 1
    apply Finset.card_le_one_iff.mpr
    intro g h hg hh
    apply hS.1
    exact (Finset.mem_filter.mp hg).2.trans
      (Finset.mem_filter.mp hh).2.symm
  · intro i
    change m / n ≤ (bundle S.allocation i).card ∧
      (bundle S.allocation i).card ≤ m / n + 1
    rcases hS.2.2 i with h | h
    · omega
    · unfold upperSize at h
      split_ifs at h <;> omega
  · rfl
  · intro g s hs
    have hne : S.slot g ≠ s := by
      intro h
      have hsign : s.2.1 = spernerPriceSign p g := by
        rw [← h]
        exact hS.2.1 g
      exact hs hsign
    simp [spernerIntegralFlowOfAssignment, hne]

/-- The circulation's cost is literally the assignment's signed-slot score. -/
theorem spernerIntegralFlowOfAssignment_cost {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ)
    (S : SpernerSignedSlotAssignment n m) :
    spernerIntegralSlotFlowCost v alpha p eps
      (spernerIntegralFlowOfAssignment S) =
      spernerSignedSlotScore v alpha p eps S := by
  classical
  simp [spernerIntegralSlotFlowCost, spernerIntegralFlowOfAssignment,
    spernerItemSlotArcScore, spernerSignedSlotScore]

end FairDivision.FE
