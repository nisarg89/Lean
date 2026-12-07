import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleMarketResponseClosedGraph
import FairDivision.Computation.Topology.FinitePriceBoxKakutani

/-!
# Joint pseudo-market Kakutani fixed point

The joint state space is a compact convex finite-dimensional product. The
price and cheapest-allocation response has a closed graph and nonempty convex
values inside that state space. A fixed point exists by the pinned Kakutani
theorem. Supply clearing and exact mass are separate consequences.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A joint fixed point of price and cheapest-demand responses exists. -/
theorem exists_divisibleMarketFixedPoint
    (n m : ℕ) (q budget cap : ℝ)
    (hq : 0 ≤ q) (hbudget : 0 < budget) (hcap : 0 ≤ cap)
    (v : Fin n → Fin m → ℝ) :
    ∃ (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ),
      p ∈ FairDivision.Topology.finitePriceBox m cap ∧
      x ∈ divisibleAtMostAllocation n m q ∧
      p ∈ divisiblePriceBestResponse m cap (divisibleExcess x) ∧
      x ∈ divisibleCheapestAllocationResponse n m q budget v p := by
  let S := divisibleMarketDomain n m q cap
  let response : S → Set ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) :=
    fun state => divisibleMarketResponse n m q budget cap v state.1
  have hclosed : closedGraph response := by
    have hmap : Continuous
        (fun t : S × ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) =>
          (t.1.1, t.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact (divisibleMarketResponse_closedGraph n m q budget cap hq hbudget v).preimage hmap
  have hvalues (state : S) :
      response state ⊆ S ∧ Convex ℝ (response state) ∧
        (response state).Nonempty := by
    exact ⟨divisibleMarketResponse_subset_domain n m q budget cap v state.1,
      divisibleMarketResponse_convex n m q budget cap v state.1,
      divisibleMarketResponse_nonempty n m q budget cap
        hq hbudget.le hcap v state.1⟩
  obtain ⟨state, hfixed⟩ := kakutani_fixed_point S
    (divisibleMarketDomain_convex n m q cap)
    (divisibleMarketDomain_isCompact n m q cap hq)
    (divisibleMarketDomain_nonempty n m q cap hq hcap)
    response hclosed hvalues
  exact ⟨state.1.1, state.1.2, state.2.1, state.2.2,
    hfixed.1, hfixed.2⟩

end FairDivision.FE
