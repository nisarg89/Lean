import FairDivision.Computation.Optimization.Duality.DualBoxGraph
import FairDivision.Computation.Optimization.Prices.PriceInterlaceClosed
import FairDivision.Computation.Optimization.Prices.FairnessFlow

/-!
# Compact frame for a fixed family of FE witnesses

For a fixed tuple of balanced allocations, boxed dual feasibility,
minimum-divergence labels, and signed price interlacing are closed
conditions on the common simplex point and dual prices. The dual box
makes their feasible parameter set compact.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Closed structural conditions retained when regularizers vanish. -/
def exactWitnessFrame {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (rho gamma M : ℝ)
    (B : Fin n → BalancedAllocation n m) :
    Set (stdSimplex ℝ (Fin n) × DualPoint n m) :=
  {q | q.2 ∈ dualFeasibleBox v (simplexWeights rho q.1) M ∧
    (∀ a k : Fin n,
      fairnessDivergence hn hmn v rho gamma (B a) q.1 a ≤
        fairnessDivergence hn hmn v rho gamma (B a) q.1 k) ∧
    (∀ a b : Fin n,
      SignedPriceInterlaces (B a).1 (B b).1 (m / n + 1) q.2.2)}

theorem exactWitnessFrame_isClosed {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (rho gamma M : ℝ)
    (B : Fin n → BalancedAllocation n m) :
    IsClosed (exactWitnessFrame hn hmn v rho gamma M B) := by
  let X := stdSimplex ℝ (Fin n) × DualPoint n m
  have hDual : IsClosed {q : X |
      q.2 ∈ dualFeasibleBox v (simplexWeights rho q.1) M} :=
    dualFeasibleBox_closedGraph v (simplexWeights rho)
      (fun i => simplexWeights_continuous rho i) M
  have hMin : IsClosed {q : X | ∀ a k : Fin n,
      fairnessDivergence hn hmn v rho gamma (B a) q.1 a ≤
        fairnessDivergence hn hmn v rho gamma (B a) q.1 k} := by
    simpa [Set.ofPred_forall, Function.comp_def] using
      (isClosed_iInter fun a : Fin n =>
        isClosed_iInter fun k : Fin n =>
          isClosed_le
            ((fairnessDivergence_continuous hn hmn v rho gamma
              (B a) a).comp continuous_fst)
            ((fairnessDivergence_continuous hn hmn v rho gamma
              (B a) k).comp continuous_fst))
  have hPrice : IsClosed {q : X | ∀ a b : Fin n,
      SignedPriceInterlaces (B a).1 (B b).1 (m / n + 1) q.2.2} := by
    simpa [Set.ofPred_forall, Set.preimage, Function.comp_def] using
      (isClosed_iInter fun a : Fin n =>
        isClosed_iInter fun b : Fin n =>
          (signedPriceInterlaces_isClosed (B a).1 (B b).1
            (m / n + 1)).preimage
              (continuous_snd.comp continuous_snd))
  have heq : exactWitnessFrame hn hmn v rho gamma M B =
      {q : X | q.2 ∈ dualFeasibleBox v (simplexWeights rho q.1) M} ∩
      {q : X | ∀ a k : Fin n,
        fairnessDivergence hn hmn v rho gamma (B a) q.1 a ≤
          fairnessDivergence hn hmn v rho gamma (B a) q.1 k} ∩
      {q : X | ∀ a b : Fin n,
        SignedPriceInterlaces (B a).1 (B b).1 (m / n + 1) q.2.2} := by
    ext q
    simp only [exactWitnessFrame, Set.mem_inter_iff, Set.mem_setOf_eq]
    tauto
  rw [heq]
  exact (hDual.inter hMin).inter hPrice

theorem exactWitnessFrame_isCompact {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (rho gamma M : ℝ)
    (B : Fin n → BalancedAllocation n m) :
    IsCompact (exactWitnessFrame hn hmn v rho gamma M B) := by
  let lo : DualPoint n m := (fun _ => -M, fun _ => -M)
  let hi : DualPoint n m := (fun _ => M, fun _ => M)
  have hsub : exactWitnessFrame hn hmn v rho gamma M B ⊆
      (Set.univ : Set (stdSimplex ℝ (Fin n))) ×ˢ Set.Icc lo hi := by
    intro q hq
    obtain ⟨hξ, hp, _⟩ := hq.1
    constructor
    · trivial
    · constructor
      · constructor
        · intro i
          exact (abs_le.mp (hξ i)).1
        · intro g
          exact (abs_le.mp (hp g)).1
      · constructor
        · intro i
          exact (abs_le.mp (hξ i)).2
        · intro g
          exact (abs_le.mp (hp g)).2
  exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
    (exactWitnessFrame_isClosed hn hmn v rho gamma M B) hsub

end FairDivision.Optimization
