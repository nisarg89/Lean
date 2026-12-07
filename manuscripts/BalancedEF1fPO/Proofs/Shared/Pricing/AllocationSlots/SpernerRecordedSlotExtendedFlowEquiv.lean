import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotLPRows

/-!
# Compact LP and five-arc rational circulation

The item's compact LP columns touch three rows. The five-arc extension
restores directed node-arc incidence. This module stages the exact local
conservation expansion and feasibility equivalence; it remains uncompiled
until the shared Lean compiler is handed back. No integrality or optimizer
claim is made here.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

private abbrev SpernerSlotArcIndex (n m : ℕ) :=
  Fin m ⊕ ((Fin m × SpernerSignedSlot n (m / n)) ⊕
    (SpernerSignedSlot n (m / n) ⊕ (Fin n ⊕ PUnit.{1})))

/-- Separate arc identities of all five network classes, including every
parallel item-to-slot arc. -/
private def spernerSlotArcEquiv (n m : ℕ) :
    SpernerSlotArc n m ≃ SpernerSlotArcIndex n m where
  toFun
    | .sourceItem g => .inl g
    | .itemSlot g s => .inr (.inl (g, s))
    | .slotAgent s => .inr (.inr (.inl s))
    | .agentSink i => .inr (.inr (.inr (.inl i)))
    | .sinkSource => .inr (.inr (.inr (.inr PUnit.unit)))
  invFun
    | .inl g => .sourceItem g
    | .inr (.inl (g, s)) => .itemSlot g s
    | .inr (.inr (.inl s)) => .slotAgent s
    | .inr (.inr (.inr (.inl i))) => .agentSink i
    | .inr (.inr (.inr (.inr _))) => .sinkSource
  left_inv := by
    intro e
    cases e <;> rfl
  right_inv := by
    intro z
    rcases z with g | z
    · rfl
    rcases z with e | z
    · rfl
    rcases z with s | z
    · rfl
    rcases z with i | z
    · rfl
    rcases z with ⟨⟩
    rfl

/-- Finite sums over arc identities split into the five manuscript classes. -/
theorem spernerSlotArc_sum {n m : ℕ}
    (f : SpernerSlotArc n m → ℚ) :
    (∑ e : SpernerSlotArc n m, f e) =
      (∑ g : Fin m, f (.sourceItem g)) +
      (∑ g : Fin m, ∑ s : SpernerSignedSlot n (m / n),
        f (.itemSlot g s)) +
      (∑ s : SpernerSignedSlot n (m / n), f (.slotAgent s)) +
      (∑ i : Fin n, f (.agentSink i)) + f .sinkSource := by
  classical
  calc
    (∑ e : SpernerSlotArc n m, f e) =
        ∑ z : SpernerSlotArcIndex n m,
          f ((spernerSlotArcEquiv n m).symm z) :=
      ((spernerSlotArcEquiv n m).symm.sum_comp f).symm
    _ = _ := by
      simp [spernerSlotArcEquiv, Fintype.sum_sum_type,
        Fintype.sum_prod_type, add_assoc]

/-- Conservation stated as the five explicit local equations of the
manuscript network. The sink equation is retained even though it follows
from the others and the fixed source-item amounts. -/
def SpernerRationalSlotFlow.LocalConserved {n m : ℕ}
    (F : SpernerRationalSlotFlow n m) : Prop :=
  F .sinkSource = (∑ g : Fin m, F (.sourceItem g)) ∧
  (∀ g : Fin m,
    F (.sourceItem g) =
      ∑ s : SpernerSignedSlot n (m / n), F (.itemSlot g s)) ∧
  (∀ s : SpernerSignedSlot n (m / n),
    F (.slotAgent s) = ∑ g : Fin m, F (.itemSlot g s)) ∧
  (∀ i : Fin n,
    F (.agentSink i) =
      ∑ s ∈ (Finset.univ.filter
        (fun s : SpernerSignedSlot n (m / n) => s.1 = i)),
          F (.slotAgent s)) ∧
  F .sinkSource = (∑ i : Fin n, F (.agentSink i))

private theorem incidence_source {n m : ℕ}
    (F : SpernerRationalSlotFlow n m) :
    (∑ e : SpernerSlotArc n m,
      directedIncidenceRat SpernerSlotArc.tail SpernerSlotArc.head
        (.source : SpernerSlotVertex n m) e * F e) =
      (∑ g : Fin m, F (.sourceItem g)) - F .sinkSource := by
  rw [spernerSlotArc_sum]
  simp [directedIncidenceRat, SpernerSlotArc.tail, SpernerSlotArc.head]
  ring

private theorem incidence_item {n m : ℕ}
    (F : SpernerRationalSlotFlow n m) (g : Fin m) :
    (∑ e : SpernerSlotArc n m,
      directedIncidenceRat SpernerSlotArc.tail SpernerSlotArc.head
        (.item g) e * F e) =
      (∑ s : SpernerSignedSlot n (m / n), F (.itemSlot g s)) -
        F (.sourceItem g) := by
  rw [spernerSlotArc_sum]
  simp [directedIncidenceRat, SpernerSlotArc.tail, SpernerSlotArc.head,
    Finset.sum_sub_distrib]
  ring

private theorem incidence_slot {n m : ℕ}
    (F : SpernerRationalSlotFlow n m)
    (s : SpernerSignedSlot n (m / n)) :
    (∑ e : SpernerSlotArc n m,
      directedIncidenceRat SpernerSlotArc.tail SpernerSlotArc.head
        (.signedSlot s) e * F e) =
      F (.slotAgent s) - (∑ g : Fin m, F (.itemSlot g s)) := by
  rw [spernerSlotArc_sum]
  simp [directedIncidenceRat, SpernerSlotArc.tail, SpernerSlotArc.head,
    Finset.sum_sub_distrib]
  ring

private theorem incidence_agent {n m : ℕ}
    (F : SpernerRationalSlotFlow n m) (i : Fin n) :
    (∑ e : SpernerSlotArc n m,
      directedIncidenceRat SpernerSlotArc.tail SpernerSlotArc.head
        (.agent i) e * F e) =
      F (.agentSink i) -
        ∑ s ∈ (Finset.univ.filter
          (fun s : SpernerSignedSlot n (m / n) => s.1 = i)),
            F (.slotAgent s) := by
  rw [spernerSlotArc_sum]
  simp [directedIncidenceRat, SpernerSlotArc.tail, SpernerSlotArc.head,
    Finset.sum_filter, Finset.sum_sub_distrib]
  have heq :
      (∑ s : SpernerSignedSlot n (m / n),
        if i = s.1 then F (.slotAgent s) else 0) =
      (∑ s : SpernerSignedSlot n (m / n),
        if s.1 = i then F (.slotAgent s) else 0) := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s.1 = i
    · simp only [h, ite_true]
    · have hrev : i ≠ s.1 := Ne.symm h
      simp only [h, hrev, ite_false]
  rw [heq]
  ring

private theorem incidence_sink {n m : ℕ}
    (F : SpernerRationalSlotFlow n m) :
    (∑ e : SpernerSlotArc n m,
      directedIncidenceRat SpernerSlotArc.tail SpernerSlotArc.head
        (.sink : SpernerSlotVertex n m) e * F e) =
      F .sinkSource - (∑ i : Fin n, F (.agentSink i)) := by
  rw [spernerSlotArc_sum]
  simp [directedIncidenceRat, SpernerSlotArc.tail, SpernerSlotArc.head,
    Finset.sum_sub_distrib]
  ring

/-- Directed-incidence equations are precisely the five local flow
conservation equations, one for each vertex class. -/
theorem spernerRationalSlotFlow_conserved_iff_local {n m : ℕ}
    (F : SpernerRationalSlotFlow n m) :
    F.Conserved ↔ F.LocalConserved := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hs := h (.source)
      rw [incidence_source] at hs
      linarith
    · intro g
      have hg := h (.item g)
      rw [incidence_item] at hg
      linarith
    · intro s
      have hs := h (.signedSlot s)
      rw [incidence_slot] at hs
      linarith
    · intro i
      have hi := h (.agent i)
      rw [incidence_agent] at hi
      linarith
    · have hs := h (.sink)
      rw [incidence_sink] at hs
      linarith
  · intro h v
    rcases h with ⟨hsource, hitem, hslot, hagent, hsink⟩
    cases v with
    | source => rw [incidence_source]; linarith
    | item g => rw [incidence_item]; linarith [hitem g]
    | signedSlot s => rw [incidence_slot]; linarith [hslot s]
    | agent i => rw [incidence_agent]; linarith [hagent i]
    | sink => rw [incidence_sink]; linarith

/-- Aggregating the agent lanes counts every item-slot arc exactly once. -/
private theorem sum_agentMass_eq_sum_itemMass {n m : ℕ}
    (x : SpernerRecordedSlotLPEdge n m → ℚ) :
    (∑ i : Fin n, spernerRecordedLPAgentMass x i) =
      ∑ g : Fin m, spernerRecordedLPItemMass x g := by
  classical
  calc
    (∑ i : Fin n, spernerRecordedLPAgentMass x i) =
      ∑ s : SpernerSignedSlot n (m / n), spernerRecordedLPSlotMass x s := by
        simpa only [spernerRecordedLPAgentMass] using
          (Finset.sum_fiberwise
            (Finset.univ : Finset (SpernerSignedSlot n (m / n)))
            (fun s => s.1) (spernerRecordedLPSlotMass x))
    _ = ∑ g : Fin m, spernerRecordedLPItemMass x g := by
      change (∑ s : SpernerSignedSlot n (m / n),
        ∑ g : Fin m, x (g, s)) =
        (∑ g : Fin m, ∑ s : SpernerSignedSlot n (m / n), x (g, s))
      exact Finset.sum_comm

/-- Any compact feasible LP point extends to a genuine rational circulation
on the manuscript's five arc classes. -/
theorem spernerRationalSlotFlowOfLP_feasible {n m : ℕ}
    (sign : Fin m → Bool) (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (hx : SpernerRecordedSlotLPFeasible sign x) :
    (spernerRationalSlotFlowOfLP x).FeasibleForSign sign := by
  classical
  obtain ⟨hnonneg, hitem, hslot, hagent, hsign⟩ :=
    (spernerRecordedSlotLPFeasible_iff_expanded sign x).mp hx
  have htotal : (∑ i : Fin n, spernerRecordedLPAgentMass x i) =
      (m : ℚ) := by
    rw [sum_agentMass_eq_sum_itemMass]
    simp [hitem]
  have hlocal : (spernerRationalSlotFlowOfLP x).LocalConserved := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [spernerRationalSlotFlowOfLP]
    · intro g
      simpa [spernerRationalSlotFlowOfLP,
        spernerRecordedLPItemMass] using (hitem g).symm
    · intro s
      rfl
    · intro i
      rfl
    · simpa [spernerRationalSlotFlowOfLP,
        spernerRecordedLPAgentMass,
        spernerRecordedLPSlotMass] using htotal.symm
  refine ⟨(spernerRationalSlotFlow_conserved_iff_local _).mpr hlocal,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    cases e with
    | sourceItem g => simp [spernerRationalSlotFlowOfLP]
    | itemSlot g s => exact hnonneg (g, s)
    | slotAgent s =>
        change 0 ≤ ∑ g : Fin m, x (g, s)
        exact Finset.sum_nonneg (fun g _ => hnonneg (g, s))
    | agentSink i =>
        change 0 ≤ spernerRecordedLPAgentMass x i
        exact Finset.sum_nonneg (fun s _ =>
          Finset.sum_nonneg (fun g _ => hnonneg (g, s)))
    | sinkSource =>
        change (0 : ℚ) ≤ (m : ℚ)
        exact_mod_cast Nat.zero_le m
  · intro g
    rfl
  · intro g s
    change x (g, s) ≤ 1
    calc
      x (g, s) ≤ spernerRecordedLPItemMass x g := by
        unfold spernerRecordedLPItemMass
        exact Finset.single_le_sum
          (fun s' _ => hnonneg (g, s')) (Finset.mem_univ s)
      _ = 1 := hitem g
  · intro s
    exact hslot s
  · intro i
    exact hagent i
  · rfl
  · intro g s hbad
    exact hsign g s hbad

/-- Projection of every feasible five-arc rational circulation satisfies the
compact LP rows, with no integrality assumption. -/
theorem spernerRationalSlotFlow_project_feasible {n m : ℕ}
    (sign : Fin m → Bool) (F : SpernerRationalSlotFlow n m)
    (hF : F.FeasibleForSign sign) :
    SpernerRecordedSlotLPFeasible sign F.project := by
  classical
  obtain ⟨hcon, hnonneg, hsource, _, hslotCap,
    hagentCap, _, hsign⟩ := hF
  obtain ⟨_, hitem, hslot, hagent, _⟩ :=
    (spernerRationalSlotFlow_conserved_iff_local F).mp hcon
  apply (spernerRecordedSlotLPFeasible_iff_expanded sign F.project).mpr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    exact hnonneg (.itemSlot e.1 e.2)
  · intro g
    change (∑ s : SpernerSignedSlot n (m / n),
      F (.itemSlot g s)) = 1
    rw [← hitem g, hsource g]
  · intro s
    change (∑ g : Fin m, F (.itemSlot g s)) ≤ 1
    rw [← hslot s]
    exact hslotCap s
  · intro i
    change ((m / n : ℕ) : ℚ) ≤
      (∑ s ∈ Finset.univ.filter
        (fun s : SpernerSignedSlot n (m / n) => s.1 = i),
          ∑ g : Fin m, F (.itemSlot g s)) ∧
      (∑ s ∈ Finset.univ.filter
        (fun s : SpernerSignedSlot n (m / n) => s.1 = i),
          ∑ g : Fin m, F (.itemSlot g s)) ≤
        ((m / n + 1 : ℕ) : ℚ)
    simp_rw [← hslot]
    rw [← hagent i]
    exact hagentCap i
  · intro g s hbad
    exact hsign g s hbad

/-- Every feasible five-arc rational circulation is determined by its
item-to-slot projection. This identifies the compact LP with the feasible
extended formulation, not merely with its image. -/
theorem spernerRationalSlotFlowOfLP_project_eq_of_feasible {n m : ℕ}
    (sign : Fin m → Bool) (F : SpernerRationalSlotFlow n m)
    (hF : F.FeasibleForSign sign) :
    spernerRationalSlotFlowOfLP F.project = F := by
  classical
  obtain ⟨hcon, _, hsource, _, _, _, hsink, _⟩ := hF
  obtain ⟨_, _, hslot, hagent, _⟩ :=
    (spernerRationalSlotFlow_conserved_iff_local F).mp hcon
  funext e
  cases e with
  | sourceItem g =>
      simpa [spernerRationalSlotFlowOfLP] using (hsource g).symm
  | itemSlot g s =>
      rfl
  | slotAgent s =>
      simpa [spernerRationalSlotFlowOfLP,
        SpernerRationalSlotFlow.project] using (hslot s).symm
  | agentSink i =>
      change (∑ s ∈ Finset.univ.filter
        (fun s : SpernerSignedSlot n (m / n) => s.1 = i),
          ∑ g : Fin m, F (.itemSlot g s)) = F (.agentSink i)
      simp_rw [← hslot]
      exact (hagent i).symm
  | sinkSource =>
      simpa [spernerRationalSlotFlowOfLP] using hsink.symm

/-- The compact LP and the canonical five-arc rational circulation have
exactly the same feasible points after projection/extension. -/
theorem spernerRecordedSlotLPFeasible_iff_extendedFlow {n m : ℕ}
    (sign : Fin m → Bool) (x : SpernerRecordedSlotLPEdge n m → ℚ) :
    SpernerRecordedSlotLPFeasible sign x ↔
      (spernerRationalSlotFlowOfLP x).FeasibleForSign sign := by
  constructor
  · exact spernerRationalSlotFlowOfLP_feasible sign x
  · intro hF
    have hx := spernerRationalSlotFlow_project_feasible
      sign (spernerRationalSlotFlowOfLP x) hF
    simpa only [spernerRationalSlotFlowOfLP_project] using hx

end FairDivision.FE
