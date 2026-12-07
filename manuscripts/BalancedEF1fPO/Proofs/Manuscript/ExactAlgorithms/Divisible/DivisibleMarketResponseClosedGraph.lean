import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleMarketResponse
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleCheapestClosedGraph

/-!
# Closed graph of the joint pseudo-market response

The price-response graph is closed in excess-price coordinates. Each agent's
cheapest-demand graph is closed in price-row coordinates. Finite intersection
after continuous coordinate projections gives the joint graph.
-/

set_option autoImplicit false

namespace FairDivision.FE

theorem divisibleExcess_continuous {n m : ℕ} :
    Continuous (divisibleExcess :
      (Fin n → Fin m → ℝ) → (Fin m → ℝ)) := by
  apply continuous_pi
  intro g
  exact (continuous_finset_sum _ (fun i _ =>
    (continuous_apply g).comp (continuous_apply i))).sub continuous_const

/-- The joint response has a closed graph in the ambient price-allocation
product space. -/
theorem divisibleMarketResponse_closedGraph
    (n m : ℕ) (q budget cap : ℝ)
    (hq : 0 ≤ q) (hbudget : 0 < budget)
    (v : Fin n → Fin m → ℝ) :
    IsClosed {t : ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) ×
        ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) |
      t.2 ∈ divisibleMarketResponse n m q budget cap v t.1} := by
  have hprice : IsClosed {t : ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) ×
        ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) |
      t.2.1 ∈ divisiblePriceBestResponse m cap (divisibleExcess t.1.2)} := by
    have hmap : Continuous (fun t : ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) ×
        ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) =>
        (divisibleExcess t.1.2, t.2.1)) :=
      (divisibleExcess_continuous.comp
        (continuous_snd.comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_snd)
    exact (divisiblePriceBestResponse_closedGraph m cap).preimage hmap
  have hrow (i : Fin n) : IsClosed
      {t : ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) ×
          ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) |
        t.2.2 i ∈ divisibleCheapestDemand m q budget (v i) t.1.1} := by
    have hmap : Continuous (fun t : ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) ×
        ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) =>
        (t.1.1, t.2.2 i)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
    exact (divisibleCheapestDemand_closedGraph m q budget hq hbudget
      (v i)).preimage hmap
  have hall : IsClosed {t : ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) ×
        ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) |
      ∀ i, t.2.2 i ∈ divisibleCheapestDemand m q budget (v i) t.1.1} := by
    have h : IsClosed (⋂ i : Fin n,
        {t : ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) ×
          ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) |
          t.2.2 i ∈ divisibleCheapestDemand m q budget (v i) t.1.1}) :=
      isClosed_iInter hrow
    convert h using 1 <;> ext t <;> simp
  have hset : {t : ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) ×
        ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) |
      t.2 ∈ divisibleMarketResponse n m q budget cap v t.1} =
      {t | t.2.1 ∈ divisiblePriceBestResponse m cap
        (divisibleExcess t.1.2)} ∩
      {t | ∀ i, t.2.2 i ∈ divisibleCheapestDemand m q budget (v i) t.1.1} := by
    ext t
    rfl
  rw [hset]
  exact hprice.inter hall

end FairDivision.FE
