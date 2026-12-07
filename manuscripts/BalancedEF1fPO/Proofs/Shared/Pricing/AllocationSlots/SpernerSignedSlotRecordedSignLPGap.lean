import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRecordedSignLPEmbedding

/-!
# The exact flow-integrality boundary for rational dual existence

The finite integral maximum is easy and already available pointwise in the
canonical-sign model. A rational LP dual at that integral value requires the
stronger statement that every feasible *fractional* fixed-sign slot flow has
no greater score than some feasible integral slotting. This module names
that integrality obligation precisely and proves the conditional composition
with the checked rational strong-duality theorem.

No theorem here asserts flow-polytope integrality. A network-incidence TU
proof or an explicit cycle/augmenting-flow decomposition must supply it.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The costed integrality statement needed at one fixed sign and rational
objective: every rational fractional flow is dominated by an integral one.
This is the remaining nontrivial network theorem, not a definition of LP
feasibility or an assumed lemma hidden in an existence theorem. -/
def SpernerRecordedSlotLPIntegralDominance {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool) : Prop :=
  ∀ x : SpernerRecordedSlotLPEdge n m → ℚ,
    SpernerRecordedSlotLPFeasible sign x →
      ∃ T : SpernerSignedSlotAssignment n m,
        T.FeasibleForSign sign ∧
          -spernerRecordedSlotScore v alpha price eps sign T ≤
            ∑ edge : SpernerRecordedSlotLPEdge n m,
              spernerRecordedSlotLPCost v alpha price eps sign edge * x edge

/-- The finite collection of capacity-feasible integral slot maps with a
specified recorded sign. -/
noncomputable def spernerRecordedFeasibleSlotMaps {n m : ℕ}
    (sign : Fin m → Bool) :
    Finset (Fin m → SpernerSignedSlot n (m / n)) := by
  classical
  exact Finset.univ.filter (fun f =>
    (⟨f⟩ : SpernerSignedSlotAssignment n m).FeasibleForSign sign)

/-- For positive agent count, every recorded sign admits a feasible slot
assignment by sorting within the two sign classes of a balanced allocation. -/
theorem spernerRecordedFeasibleSlotMaps_nonempty {n m : ℕ}
    (hn : 0 < n) (price : Fin m → ℚ) (sign : Fin m → Bool) :
    (spernerRecordedFeasibleSlotMaps (n := n) sign).Nonempty := by
  classical
  obtain ⟨B, hB⟩ := FairDivision.exists_balanced_allocation n m hn
  refine ⟨(spernerRecordedSortedSlotAssignment price sign B hB).slot, ?_⟩
  simp [spernerRecordedFeasibleSlotMaps,
    spernerRecordedSortedSlotAssignment_feasibleForSign price sign B hB]

/-- A fixed-sign integral maximum exists by a finite maximum argument.
This alone says nothing about the fractional LP optimum. -/
theorem exists_spernerRecordedSlot_integralMax {n m : ℕ}
    (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool) :
    ∃ S : SpernerSignedSlotAssignment n m,
      S.FeasibleForSign sign ∧
      ∀ T : SpernerSignedSlotAssignment n m,
        T.FeasibleForSign sign →
          spernerRecordedSlotScore v alpha price eps sign T ≤
            spernerRecordedSlotScore v alpha price eps sign S := by
  classical
  obtain ⟨f, hf, hmax⟩ :=
    Finset.exists_max_image (spernerRecordedFeasibleSlotMaps sign)
      (fun f : Fin m → SpernerSignedSlot n (m / n) =>
        spernerRecordedSlotScore v alpha price eps sign ⟨f⟩)
      (spernerRecordedFeasibleSlotMaps_nonempty hn price sign)
  refine ⟨⟨f⟩, ?_, ?_⟩
  · simpa [spernerRecordedFeasibleSlotMaps] using hf
  · intro T hT
    exact hmax T.slot (by simpa [spernerRecordedFeasibleSlotMaps] using hT)

/-- Costed flow integrality turns an integral assignment maximum into the
fractional LP objective bound required by rational strong duality. -/
theorem spernerRecordedSlotLPIntegralOptimum_of_dominance {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (hdom : SpernerRecordedSlotLPIntegralDominance
      v alpha price eps sign)
    (S : SpernerSignedSlotAssignment n m)
    (hmax : ∀ T : SpernerSignedSlotAssignment n m,
      T.FeasibleForSign sign →
        spernerRecordedSlotScore v alpha price eps sign T ≤
          spernerRecordedSlotScore v alpha price eps sign S) :
    SpernerRecordedSlotLPIntegralOptimum
      v alpha price eps sign S := by
  intro x hx
  obtain ⟨T, hT, hcost⟩ := hdom x hx
  have hscore := hmax T hT
  exact (neg_le_neg hscore).trans hcost

/-- Under the explicit costed-integrality hypothesis, the fixed integral
optimum has a rational standard-form LP dual certificate. The existence of
an integral optimum is separate and finite; this theorem exposes exactly
where fractional flow integrality is needed. -/
theorem exists_spernerRecordedSlotLP_rationalDual_of_dominance {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (hdom : SpernerRecordedSlotLPIntegralDominance
      v alpha price eps sign)
    (S : SpernerSignedSlotAssignment n m)
    (hS : S.FeasibleForSign sign)
    (hmax : ∀ T : SpernerSignedSlotAssignment n m,
      T.FeasibleForSign sign →
        spernerRecordedSlotScore v alpha price eps sign T ≤
          spernerRecordedSlotScore v alpha price eps sign S) :
    ∃ u : SpernerRecordedSlotLPRow n m → ℚ,
      (∀ row, 0 ≤ u row) ∧
      (∀ edge : SpernerRecordedSlotLPEdge n m,
        (∑ row : SpernerRecordedSlotLPRow n m,
          u row * spernerRecordedSlotLPA sign row edge) ≤
            spernerRecordedSlotLPCost v alpha price eps sign edge) ∧
      -spernerRecordedSlotScore v alpha price eps sign S ≤
        ∑ row : SpernerRecordedSlotLPRow n m,
          u row * spernerRecordedSlotLPB row := by
  exact exists_spernerRecordedSlotLP_rationalDual
    v alpha price eps sign S
    (exists_spernerRecordedSlotLP_primal sign S hS)
    (spernerRecordedSlotLPIntegralOptimum_of_dominance
      v alpha price eps sign hdom S hmax)

end FairDivision.FE
