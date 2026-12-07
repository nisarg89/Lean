import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRecordedSignLP
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotNetwork
import FairDivision.Computation.Optimization.Flow.DirectedIncidenceCut

/-!
# Extended rational fixed-sign slot-flow model

The compact item-slot LP has a column touching an item, a signed slot, and
an agent quota. The manuscript's five-arc network restores ordinary
node-arc incidence by introducing slot-to-agent and agent-to-sink arcs.
This file gives the finite rational extended formulation and the maps in
both directions. Exact feasibility/cost equivalence and integrality are
separate proof obligations; no theorem here assumes them.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A rational amount on every arc identity of the manuscript network. -/
abbrev SpernerRationalSlotFlow (n m : ℕ) := SpernerSlotArc n m → ℚ

/-- All vertex balances are directed-incidence equations. -/
def SpernerRationalSlotFlow.Conserved {n m : ℕ}
    (F : SpernerRationalSlotFlow n m) : Prop :=
  ∀ v : SpernerSlotVertex n m,
    ∑ e : SpernerSlotArc n m,
      directedIncidenceRat SpernerSlotArc.tail SpernerSlotArc.head v e * F e = 0

/-- Integer right-hand sides and unit capacities of the manuscript's
fixed-sign five-arc circulation. -/
def SpernerRationalSlotFlow.FeasibleForSign {n m : ℕ}
    (sign : Fin m → Bool) (F : SpernerRationalSlotFlow n m) : Prop :=
  F.Conserved ∧
  (∀ e, 0 ≤ F e) ∧
  (∀ g : Fin m, F (.sourceItem g) = 1) ∧
  (∀ g : Fin m, ∀ s : SpernerSignedSlot n (m / n),
    F (.itemSlot g s) ≤ 1) ∧
  (∀ s : SpernerSignedSlot n (m / n), F (.slotAgent s) ≤ 1) ∧
  (∀ i : Fin n,
    ((m / n : ℕ) : ℚ) ≤ F (.agentSink i) ∧
    F (.agentSink i) ≤ ((m / n + 1 : ℕ) : ℚ)) ∧
  F .sinkSource = (m : ℚ) ∧
  (∀ g : Fin m, ∀ s : SpernerSignedSlot n (m / n),
    s.2.1 ≠ sign g → F (.itemSlot g s) = 0)

/-- The compact LP keeps only item-to-slot amounts. -/
def SpernerRationalSlotFlow.project {n m : ℕ}
    (F : SpernerRationalSlotFlow n m) :
    SpernerRecordedSlotLPEdge n m → ℚ :=
  fun edge => F (.itemSlot edge.1 edge.2)

/-- Fill the four other arc classes from a compact item-slot vector.
The balance equations will force these values for every feasible flow. -/
def spernerRationalSlotFlowOfLP {n m : ℕ}
    (x : SpernerRecordedSlotLPEdge n m → ℚ) :
    SpernerRationalSlotFlow n m
  | .sourceItem _ => 1
  | .itemSlot g s => x (g, s)
  | .slotAgent s => ∑ g : Fin m, x (g, s)
  | .agentSink i =>
      ∑ s ∈ (Finset.univ.filter
        (fun s : SpernerSignedSlot n (m / n) => s.1 = i)),
        ∑ g : Fin m, x (g, s)
  | .sinkSource => (m : ℚ)

/-- The extended flow has the compact LP's exact minimization objective. -/
def spernerRationalSlotFlowCost {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (F : SpernerRationalSlotFlow n m) : ℚ :=
  ∑ edge : SpernerRecordedSlotLPEdge n m,
    spernerRecordedSlotLPCost v alpha price eps sign edge *
      F (.itemSlot edge.1 edge.2)

/-- Projection followed by canonical extension returns the same item-slot
amounts, regardless of feasibility. -/
theorem spernerRationalSlotFlowOfLP_project {n m : ℕ}
    (x : SpernerRecordedSlotLPEdge n m → ℚ) :
    (spernerRationalSlotFlowOfLP x).project = x := by
  funext edge
  rfl

/-- The objective depends only on the compact projection. -/
theorem spernerRationalSlotFlowCost_project {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (F : SpernerRationalSlotFlow n m) :
    spernerRationalSlotFlowCost v alpha price eps sign F =
      ∑ edge : SpernerRecordedSlotLPEdge n m,
        spernerRecordedSlotLPCost v alpha price eps sign edge * F.project edge := by
  rfl

end FairDivision.FE
