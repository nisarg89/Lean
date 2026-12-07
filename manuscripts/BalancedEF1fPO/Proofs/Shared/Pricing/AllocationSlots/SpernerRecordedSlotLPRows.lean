import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotExtendedFlow

/-!
# Explicit local constraints of the fixed-sign signed-slot LP

The standard-form row encoding is normalized into item conservation, slot
capacity, agent lower/upper quotas, forbidden-sign zero amounts, and
nonnegativity. These are precisely the conditions needed to extend the item-
slot vector to the manuscript's five-arc circulation. This source is staged
for a later focused compile; no feasibility equivalence to incidence-form
conservation is claimed by this file.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Total flow leaving one item. -/
def spernerRecordedLPItemMass {n m : ℕ}
    (x : SpernerRecordedSlotLPEdge n m → ℚ) (g : Fin m) : ℚ :=
  ∑ s : SpernerSignedSlot n (m / n), x (g, s)

/-- Total flow entering one signed slot. -/
def spernerRecordedLPSlotMass {n m : ℕ}
    (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (s : SpernerSignedSlot n (m / n)) : ℚ :=
  ∑ g : Fin m, x (g, s)

/-- Total flow from signed slots into one agent. -/
def spernerRecordedLPAgentMass {n m : ℕ}
    (x : SpernerRecordedSlotLPEdge n m → ℚ) (i : Fin n) : ℚ :=
  ∑ s ∈ (Finset.univ.filter
    (fun s : SpernerSignedSlot n (m / n) => s.1 = i)),
      spernerRecordedLPSlotMass x s

/-- The direct item, slot, agent, and sign formulation of the compact LP. -/
def SpernerRecordedSlotLPExpanded {n m : ℕ}
    (sign : Fin m → Bool) (x : SpernerRecordedSlotLPEdge n m → ℚ) : Prop :=
  (∀ edge, 0 ≤ x edge) ∧
  (∀ g, spernerRecordedLPItemMass x g = 1) ∧
  (∀ s, spernerRecordedLPSlotMass x s ≤ 1) ∧
  (∀ i, ((m / n : ℕ) : ℚ) ≤ spernerRecordedLPAgentMass x i ∧
    spernerRecordedLPAgentMass x i ≤ ((m / n + 1 : ℕ) : ℚ)) ∧
  (∀ g s, s.2.1 ≠ sign g → x (g, s) = 0)

private theorem lp_itemLower_eval {n m : ℕ}
    (sign : Fin m → Bool) (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (g : Fin m) :
    (∑ edge : SpernerRecordedSlotLPEdge n m,
      spernerRecordedSlotLPA sign (.itemLower g) edge * x edge) =
      spernerRecordedLPItemMass x g := by
  classical
  rw [Fintype.sum_prod_type]
  simp [spernerRecordedSlotLPA, spernerRecordedLPItemMass]

private theorem lp_itemUpper_eval {n m : ℕ}
    (sign : Fin m → Bool) (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (g : Fin m) :
    (∑ edge : SpernerRecordedSlotLPEdge n m,
      spernerRecordedSlotLPA sign (.itemUpper g) edge * x edge) =
      -spernerRecordedLPItemMass x g := by
  classical
  rw [Fintype.sum_prod_type]
  simp [spernerRecordedSlotLPA, spernerRecordedLPItemMass,
    Finset.sum_neg_distrib]

private theorem lp_slot_eval {n m : ℕ}
    (sign : Fin m → Bool) (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (s : SpernerSignedSlot n (m / n)) :
    (∑ edge : SpernerRecordedSlotLPEdge n m,
      spernerRecordedSlotLPA sign (.slotCapacity s) edge * x edge) =
      -spernerRecordedLPSlotMass x s := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [spernerRecordedSlotLPA, spernerRecordedLPSlotMass,
    Finset.sum_neg_distrib]

private theorem lp_agentLower_eval {n m : ℕ}
    (sign : Fin m → Bool) (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (i : Fin n) :
    (∑ edge : SpernerRecordedSlotLPEdge n m,
      spernerRecordedSlotLPA sign (.agentLower i) edge * x edge) =
      spernerRecordedLPAgentMass x i := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [spernerRecordedSlotLPA, spernerRecordedLPAgentMass,
    spernerRecordedLPSlotMass, Finset.sum_filter]

private theorem lp_agentUpper_eval {n m : ℕ}
    (sign : Fin m → Bool) (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (i : Fin n) :
    (∑ edge : SpernerRecordedSlotLPEdge n m,
      spernerRecordedSlotLPA sign (.agentUpper i) edge * x edge) =
      -spernerRecordedLPAgentMass x i := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [spernerRecordedSlotLPA, spernerRecordedLPAgentMass,
    spernerRecordedLPSlotMass, Finset.sum_filter]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp

private theorem lp_forbidden_eval {n m : ℕ}
    (sign : Fin m → Bool) (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (edge : SpernerRecordedSlotLPEdge n m)
    (hbad : edge.2.2.1 ≠ sign edge.1) :
    (∑ e : SpernerRecordedSlotLPEdge n m,
      spernerRecordedSlotLPA sign (.forbidSign edge) e * x e) =
      -x edge := by
  classical
  simp [spernerRecordedSlotLPA, hbad]

/-- The polynomial standard-form rows are equivalent to the local five-arc
constraints on the compact item-slot vector. -/
theorem spernerRecordedSlotLPFeasible_iff_expanded {n m : ℕ}
    (sign : Fin m → Bool) (x : SpernerRecordedSlotLPEdge n m → ℚ) :
    SpernerRecordedSlotLPFeasible sign x ↔
      SpernerRecordedSlotLPExpanded sign x := by
  constructor
  · intro hx
    refine ⟨hx.2, ?_, ?_, ?_, ?_⟩
    · intro g
      have hlo := hx.1 (.itemLower g)
      have hhi := hx.1 (.itemUpper g)
      rw [lp_itemLower_eval] at hlo
      rw [lp_itemUpper_eval] at hhi
      simp only [spernerRecordedSlotLPB] at hlo hhi
      linarith
    · intro s
      have h := hx.1 (.slotCapacity s)
      rw [lp_slot_eval] at h
      simp only [spernerRecordedSlotLPB] at h
      linarith
    · intro i
      have hlo := hx.1 (.agentLower i)
      have hhi := hx.1 (.agentUpper i)
      rw [lp_agentLower_eval] at hlo
      rw [lp_agentUpper_eval] at hhi
      simp only [spernerRecordedSlotLPB] at hlo hhi
      constructor <;> linarith
    · intro g s hbad
      have h := hx.1 (.forbidSign (g, s))
      rw [lp_forbidden_eval sign x (g, s) hbad] at h
      simp only [spernerRecordedSlotLPB] at h
      have hnonneg := hx.2 (g, s)
      linarith
  · intro hx
    refine ⟨?_, hx.1⟩
    intro row
    rcases hx with ⟨_, hitem, hslot, hagent, hsign⟩
    cases row with
    | itemLower g =>
        rw [lp_itemLower_eval]
        simpa [spernerRecordedSlotLPB, hitem g]
    | itemUpper g =>
        rw [lp_itemUpper_eval]
        simpa [spernerRecordedSlotLPB, hitem g]
    | slotCapacity s =>
        rw [lp_slot_eval]
        have h := hslot s
        simp only [spernerRecordedSlotLPB]
        linarith
    | agentLower i =>
        rw [lp_agentLower_eval]
        exact (hagent i).1
    | agentUpper i =>
        rw [lp_agentUpper_eval]
        simp only [spernerRecordedSlotLPB]
        linarith [(hagent i).2]
    | forbidSign edge =>
        by_cases hbad : edge.2.2.1 ≠ sign edge.1
        · rw [lp_forbidden_eval sign x edge hbad]
          simp [spernerRecordedSlotLPB, hsign edge.1 edge.2 hbad]
        · have hgood : edge.2.2.1 = sign edge.1 := not_ne_iff.mp hbad
          simp [spernerRecordedSlotLPB, spernerRecordedSlotLPA, hgood]

end FairDivision.FE
