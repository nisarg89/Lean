import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotBridge

/-!
# Existence of an optimal integral signed-slot assignment

The feasible assignments form a finite set. Mathlib's finite maximum theorem
therefore yields a best one after the sorted construction supplies a feasible
assignment. This is a mathematical existence theorem; the manuscript's
polynomial-time maximum-cost-flow algorithm remains a separate obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The finite family of integral slot maps satisfying the manuscript's
capacity, sign, and balance conditions. -/
noncomputable def spernerFeasibleSlotMaps {n m : ℕ}
    (p : Fin m → ℚ) :
    Finset (Fin m → SpernerSignedSlot n (m / n)) := by
  classical
  exact Finset.univ.filter (fun f =>
    (⟨f⟩ : SpernerSignedSlotAssignment n m).Feasible p)

/-- A positive number of agents admits a feasible signed-slot map. -/
theorem spernerFeasibleSlotMaps_nonempty {n m : ℕ}
    (hn : 0 < n) (p : Fin m → ℚ) :
    (spernerFeasibleSlotMaps (n := n) p).Nonempty := by
  classical
  obtain ⟨B, hB⟩ := FairDivision.exists_balanced_allocation n m hn
  refine ⟨(spernerSortedSlotAssignment p B hB).slot, ?_⟩
  simp [spernerFeasibleSlotMaps,
    spernerSortedSlotAssignment_feasible p B hB]

/-- Some feasible integral slotting maximizes the exact rational flow score.
No running-time claim is made by this finite-existence theorem. -/
theorem exists_spernerSignedSlot_scoreMax {n m : ℕ}
    (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ) :
    ∃ S : SpernerSignedSlotAssignment n m,
      S.Feasible p ∧
      ∀ T : SpernerSignedSlotAssignment n m, T.Feasible p →
        spernerSignedSlotScore v alpha p eps T ≤
          spernerSignedSlotScore v alpha p eps S := by
  classical
  obtain ⟨f, hf, hmax⟩ :=
    Finset.exists_max_image (spernerFeasibleSlotMaps p)
      (fun f : Fin m → SpernerSignedSlot n (m / n) =>
        spernerSignedSlotScore v alpha p eps ⟨f⟩)
      (spernerFeasibleSlotMaps_nonempty hn p)
  refine ⟨⟨f⟩, ?_, ?_⟩
  · simpa [spernerFeasibleSlotMaps] using hf
  · intro T hT
    exact hmax T.slot (by simpa [spernerFeasibleSlotMaps] using hT)

/-- The finite optimal signed-slot map projects to a maximizer of the
manuscript's perturbed balanced score. The construction is noncomputable;
certifying its polynomial-time implementation is a separate FE obligation. -/
theorem exists_spernerSignedSlot_projected_scoreMax {n m : ℕ}
    (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ) (heps : 0 ≤ eps) :
    ∃ B : Allocation n m,
      FairDivision.Optimization.IsScoreMax
        (fun i g => (v i g : ℝ))
        (fun i => (alpha i : ℝ)) (fun g => (p g : ℝ))
        (eps : ℝ) B := by
  obtain ⟨S, hS, hmax⟩ :=
    exists_spernerSignedSlot_scoreMax hn v alpha p eps
  refine ⟨S.allocation, ?_⟩
  exact spernerSignedSlot_max_implies_scoreMax
    v alpha p eps (spernerSlotPrefixBridge_of_nonneg v alpha p eps heps)
    S hS hmax

end FairDivision.FE
