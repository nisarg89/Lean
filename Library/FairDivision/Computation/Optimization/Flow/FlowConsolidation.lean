import FairDivision.Computation.Optimization.Flow.FlowOrder

/-!
# Consolidating minimum-divergence witnesses

If every positive flow increases one common real potential, a witness
whose designated minimum-divergence vertex minimizes the potential has
zero divergence everywhere. Ordered-flow acyclicity then forces every
flow in that witness to vanish.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Divergence of a general flow at a vertex. -/
def orderedFlowDivergence {n : ℕ} {W : Type*}
    (F : W → Fin n → Fin n → ℝ) (X : W) (i : Fin n) : ℝ :=
  (∑ j : Fin n, F X i j) - (∑ j : Fin n, F X j i)

theorem sum_orderedFlowDivergence_eq_zero {n : ℕ} {W : Type*}
    (F : W → Fin n → Fin n → ℝ) (X : W) :
    (∑ i : Fin n, orderedFlowDivergence F X i) = 0 := by
  unfold orderedFlowDivergence
  rw [Finset.sum_sub_distrib]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, F X j i) =
        (∑ i : Fin n, ∑ j : Fin n, F X i j) := by
    rw [Finset.sum_comm]
  rw [hswap]
  ring

/-- A common strict potential and one minimum-divergence witness per
vertex produce a witness with no positive flow. -/
theorem exists_zero_ordered_flow_witness {n : ℕ} {W : Type*}
    (hn : 0 < n) (B : Fin n → W)
    (F : W → Fin n → Fin n → ℝ) (c : Fin n → ℝ)
    (hF : ∀ X i j, 0 ≤ F X i j)
    (hinc : ∀ X i j, 0 < F X i j → c i < c j)
    (hmin : ∀ a k,
      orderedFlowDivergence F (B a) a ≤
        orderedFlowDivergence F (B a) k) :
    ∃ a : Fin n, ∀ i j, F (B a) i j = 0 := by
  let a0 : Fin n := ⟨0, hn⟩
  obtain ⟨a, _, hca⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin n)) c
      ⟨a0, Finset.mem_univ a0⟩
  have hca' (k : Fin n) : c a ≤ c k := hca k (Finset.mem_univ k)
  have hnoincoming (k : Fin n) : F (B a) k a = 0 := by
    by_contra hne
    have hpos : 0 < F (B a) k a :=
      lt_of_le_of_ne (hF (B a) k a) (Ne.symm hne)
    exact (not_lt_of_ge (hca' k)) (hinc (B a) k a hpos)
  have hDa_nonneg : 0 ≤ orderedFlowDivergence F (B a) a := by
    unfold orderedFlowDivergence
    simp_rw [hnoincoming]
    simp only [Finset.sum_const_zero, sub_zero]
    exact Finset.sum_nonneg (fun j _ => hF (B a) a j)
  have hD_nonneg (k : Fin n) :
      0 ≤ orderedFlowDivergence F (B a) k :=
    le_trans hDa_nonneg (hmin a k)
  have hD_zero (k : Fin n) :
      orderedFlowDivergence F (B a) k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => hD_nonneg k)).mp
        (sum_orderedFlowDivergence_eq_zero F (B a)) k
        (Finset.mem_univ k)
  have hdiv (k : Fin n) :
      (∑ j : Fin n, F (B a) k j) =
        (∑ j : Fin n, F (B a) j k) :=
    sub_eq_zero.mp (hD_zero k)
  exact ⟨a, flow_eq_zero_of_increasing_potential
    (F (B a)) c (hF (B a)) (hinc (B a)) hdiv⟩

end FairDivision.Optimization
