import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotLPRows
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRecordedSignLPEmbedding
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotNetworkDecode

/-!
# Decoding an integral recorded-sign slot LP point

An integer-valued feasible point of the compact item-slot LP extends to the
manuscript's five-arc integral circulation. Give a synthetic nonzero price
with the recorded sign to the existing circulation decoder, then forget that
synthetic price. The resulting slot assignment has the recorded sign and its
negative score is exactly the compact LP cost at the original prices.

This is a mathematical decoding and objective identity, with no runtime claim.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A nonzero dummy price realizes any fixed recorded sign pattern. -/
private def recordedSignDummyPrice {m : ℕ} (sign : Fin m → Bool) : Fin m → ℚ :=
  fun g => if sign g then 1 else -1

private theorem recordedSignDummyPrice_sign {m : ℕ}
    (sign : Fin m → Bool) (g : Fin m) :
    spernerPriceSign (recordedSignDummyPrice sign) g = sign g := by
  cases h : sign g <;>
    simp [recordedSignDummyPrice, spernerPriceSign, h]

/-- Nonnegative integral item-slot amounts, represented as natural numbers. -/
private noncomputable def integralRecordedSlotNat {n m : ℕ}
    (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (hint : ∀ edge, ∃ z : ℤ, x edge = (z : ℚ))
    (edge : SpernerRecordedSlotLPEdge n m) : ℕ :=
  (Classical.choose (hint edge)).toNat

private theorem integralRecordedSlotNat_cast {n m : ℕ}
    (sign : Fin m → Bool) (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (hx : SpernerRecordedSlotLPFeasible sign x)
    (hint : ∀ edge, ∃ z : ℤ, x edge = (z : ℚ))
    (edge : SpernerRecordedSlotLPEdge n m) :
    ((integralRecordedSlotNat x hint edge : ℕ) : ℚ) = x edge := by
  let z : ℤ := Classical.choose (hint edge)
  have hz : x edge = (z : ℚ) := Classical.choose_spec (hint edge)
  have hnonneg : 0 ≤ z := by
    have hq : (0 : ℚ) ≤ (z : ℚ) := by simpa only [← hz] using hx.2 edge
    exact_mod_cast hq
  have hcast : ((z.toNat : ℤ) : ℚ) = (z : ℚ) := by
    exact congrArg (fun q : ℤ => (q : ℚ)) (Int.toNat_of_nonneg hnonneg)
  change ((z.toNat : ℤ) : ℚ) = x edge
  exact hcast.trans hz.symm

/-- Fill the four non-assignment arc classes by conservation. -/
private noncomputable def integralFlowOfRecordedSlotLP {n m : ℕ}
    (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (hint : ∀ edge, ∃ z : ℤ, x edge = (z : ℚ)) :
    SpernerIntegralSlotFlow n m where
  sourceItem := fun _ => 1
  itemSlot := fun g s => integralRecordedSlotNat x hint (g, s)
  slotAgent := fun s => ∑ g : Fin m, integralRecordedSlotNat x hint (g, s)
  agentSink := fun i =>
    ∑ s ∈ (Finset.univ.filter
      (fun s : SpernerSignedSlot n (m / n) => s.1 = i)),
        ∑ g : Fin m, integralRecordedSlotNat x hint (g, s)
  sinkSource := m

private theorem integralFlowOfRecordedSlotLP_itemMass {n m : ℕ}
    (sign : Fin m → Bool) (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (hx : SpernerRecordedSlotLPFeasible sign x)
    (hint : ∀ edge, ∃ z : ℤ, x edge = (z : ℚ)) (g : Fin m) :
    (∑ s : SpernerSignedSlot n (m / n),
      (integralFlowOfRecordedSlotLP x hint).itemSlot g s) = 1 := by
  have hitem := ((spernerRecordedSlotLPFeasible_iff_expanded sign x).mp hx).2.1 g
  have hcast :
      ((∑ s : SpernerSignedSlot n (m / n),
        (integralFlowOfRecordedSlotLP x hint).itemSlot g s : ℕ) : ℚ) =
        spernerRecordedLPItemMass x g := by
    simp [integralFlowOfRecordedSlotLP, spernerRecordedLPItemMass,
      integralRecordedSlotNat_cast sign x hx hint]
  exact_mod_cast hcast.trans hitem

/-- The extended natural circulation has exactly the LP's local capacities,
agent quotas, and recorded sign. -/
private theorem integralFlowOfRecordedSlotLP_feasible {n m : ℕ}
    (sign : Fin m → Bool) (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (hx : SpernerRecordedSlotLPFeasible sign x)
    (hint : ∀ edge, ∃ z : ℤ, x edge = (z : ℚ)) :
    (integralFlowOfRecordedSlotLP x hint).Feasible
      (recordedSignDummyPrice sign) := by
  classical
  let F : SpernerIntegralSlotFlow n m := integralFlowOfRecordedSlotLP x hint
  rcases (spernerRecordedSlotLPFeasible_iff_expanded sign x).mp hx with
    ⟨_, hitem, hslot, hagent, hforbid⟩
  have hmass (g : Fin m) :
      (∑ s : SpernerSignedSlot n (m / n), F.itemSlot g s) = 1 :=
    integralFlowOfRecordedSlotLP_itemMass sign x hx hint g
  have hconserved : F.Conserved := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [F, integralFlowOfRecordedSlotLP]
    · intro g
      simpa [F, integralFlowOfRecordedSlotLP] using (hmass g).symm
    · intro s
      rfl
    · intro i
      rfl
    · change (∑ i : Fin n,
          ∑ s ∈ (Finset.univ.filter
            (fun s : SpernerSignedSlot n (m / n) => s.1 = i)),
              ∑ g : Fin m, integralRecordedSlotNat x hint (g, s)) = m
      calc
        _ = ∑ s : SpernerSignedSlot n (m / n),
              ∑ g : Fin m, integralRecordedSlotNat x hint (g, s) := by
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm]
          simp
        _ = ∑ g : Fin m,
              ∑ s : SpernerSignedSlot n (m / n),
                integralRecordedSlotNat x hint (g, s) := Finset.sum_comm
        _ = ∑ g : Fin m, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro g _
          exact hmass g
        _ = m := by simp
  refine ⟨hconserved, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    rfl
  · intro g s
    have hle : F.itemSlot g s ≤
        ∑ t : SpernerSignedSlot n (m / n), F.itemSlot g t :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    simpa [hmass g] using hle
  · intro s
    have hq : ((F.slotAgent s : ℕ) : ℚ) =
        spernerRecordedLPSlotMass x s := by
      simp [F, integralFlowOfRecordedSlotLP, spernerRecordedLPSlotMass,
        integralRecordedSlotNat_cast sign x hx hint]
    have hqle : ((F.slotAgent s : ℕ) : ℚ) ≤ 1 := hq.trans_le (hslot s)
    exact_mod_cast hqle
  · intro i
    have hq : ((F.agentSink i : ℕ) : ℚ) =
        spernerRecordedLPAgentMass x i := by
      simp [F, integralFlowOfRecordedSlotLP, spernerRecordedLPAgentMass,
        spernerRecordedLPSlotMass,
        integralRecordedSlotNat_cast sign x hx hint]
    have hlo : ((m / n : ℕ) : ℚ) ≤ (F.agentSink i : ℚ) := by
      calc
        _ ≤ spernerRecordedLPAgentMass x i := (hagent i).1
        _ = (F.agentSink i : ℚ) := hq.symm
    have hhi : (F.agentSink i : ℚ) ≤ ((m / n + 1 : ℕ) : ℚ) :=
      hq.trans_le (hagent i).2
    constructor
    · exact_mod_cast hlo
    · exact_mod_cast hhi
  · rfl
  · intro g s hbad
    have hbad' : s.2.1 ≠ sign g := by
      simpa only [recordedSignDummyPrice_sign] using hbad
    have hxzero : x (g, s) = 0 := hforbid g s hbad'
    have hq : ((F.itemSlot g s : ℕ) : ℚ) = 0 :=
      (integralRecordedSlotNat_cast sign x hx hint (g, s)).trans hxzero
    exact_mod_cast hq

/-- An integral feasible LP point is exactly the indicator vector of one
recorded-sign feasible signed-slot assignment. Its LP cost equals minus that
assignment's fixed-sign score at the original prices. -/
theorem exists_assignment_of_integral_spernerRecordedSlotLP {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (x : SpernerRecordedSlotLPEdge n m → ℚ)
    (hx : SpernerRecordedSlotLPFeasible sign x)
    (hint : ∀ edge, ∃ z : ℤ, x edge = (z : ℚ)) :
    ∃ S : SpernerSignedSlotAssignment n m,
      S.FeasibleForSign sign ∧
      x = spernerRecordedSlotLPOfAssignment S ∧
      (∑ edge : SpernerRecordedSlotLPEdge n m,
        spernerRecordedSlotLPCost v alpha price eps sign edge * x edge) =
          -spernerRecordedSlotScore v alpha price eps sign S := by
  classical
  let p : Fin m → ℚ := recordedSignDummyPrice sign
  let F : SpernerIntegralSlotFlow n m := integralFlowOfRecordedSlotLP x hint
  have hF : F.Feasible p := integralFlowOfRecordedSlotLP_feasible sign x hx hint
  let S : SpernerSignedSlotAssignment n m :=
    spernerAssignmentOfIntegralFlow p F hF
  have hS : S.FeasibleForSign sign := by
    have h := spernerAssignmentOfIntegralFlow_feasible p F hF
    refine ⟨h.1, ?_, h.2.2⟩
    intro g
    calc
      (S.slot g).2.1 = spernerPriceSign p g := h.2.1 g
      _ = sign g := recordedSignDummyPrice_sign sign g
  have heq : x = spernerRecordedSlotLPOfAssignment S := by
    funext edge
    rcases edge with ⟨g, s⟩
    have hnat := spernerIntegralFlow_itemSlot_eq_decoded p F hF g s
    have hq : x (g, s) = (F.itemSlot g s : ℚ) :=
      (integralRecordedSlotNat_cast sign x hx hint (g, s)).symm
    rw [hq]
    change (F.itemSlot g s : ℚ) =
      (if S.slot g = s then 1 else 0 : ℚ)
    exact_mod_cast hnat
  refine ⟨S, hS, heq, ?_⟩
  rw [heq]
  exact spernerRecordedSlotLPOfAssignment_cost v alpha price eps sign S

end FairDivision.FE
