import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleMarketDomain
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleCheapestDemand

/-!
# Joint price-allocation response correspondence

At a state `(price, allocation)`, prices maximize their dot product with
item excess demand, while each agent selects a cheapest affordable
utility-maximizing bundle. The response is nonempty and convex and remains in
the compact state domain. Closedness of the response graph is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Agentwise cheapest utility-maximizing response at common prices. -/
def divisibleCheapestAllocationResponse (n m : ℕ) (q budget : ℝ)
    (v : Fin n → Fin m → ℝ) (p : Fin m → ℝ) :
    Set (Fin n → Fin m → ℝ) :=
  {x | ∀ i, x i ∈ divisibleCheapestDemand m q budget (v i) p}

/-- Aggregate demand minus one unit of each item. -/
def divisibleExcess {n m : ℕ} (x : Fin n → Fin m → ℝ) : Fin m → ℝ :=
  fun g => (∑ i : Fin n, x i g) - 1

/-- Joint price and allocation response. -/
def divisibleMarketResponse (n m : ℕ) (q budget cap : ℝ)
    (v : Fin n → Fin m → ℝ)
    (state : (Fin m → ℝ) × (Fin n → Fin m → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) :=
  divisiblePriceBestResponse m cap (divisibleExcess state.2) ×ˢ
    divisibleCheapestAllocationResponse n m q budget v state.1

theorem divisibleCheapestAllocationResponse_nonempty
    (n m : ℕ) (q budget : ℝ) (hq : 0 ≤ q) (hbudget : 0 ≤ budget)
    (v : Fin n → Fin m → ℝ) (p : Fin m → ℝ) :
    (divisibleCheapestAllocationResponse n m q budget v p).Nonempty := by
  classical
  let x : Fin n → Fin m → ℝ := fun i =>
    (divisibleCheapestDemand_nonempty m q budget hq hbudget (v i) p).some
  refine ⟨x, ?_⟩
  intro i
  exact (divisibleCheapestDemand_nonempty m q budget hq hbudget (v i) p).some_mem

theorem divisibleCheapestAllocationResponse_convex
    (n m : ℕ) (q budget : ℝ)
    (v : Fin n → Fin m → ℝ) (p : Fin m → ℝ) :
    Convex ℝ (divisibleCheapestAllocationResponse n m q budget v p) := by
  intro x hx y hy a b ha hb hab i
  exact (divisibleCheapestDemand_convex m q budget (v i) p)
    (hx i) (hy i) ha hb hab

theorem divisibleCheapestAllocationResponse_subset_domain
    (n m : ℕ) (q budget : ℝ)
    (v : Fin n → Fin m → ℝ) (p : Fin m → ℝ) :
    divisibleCheapestAllocationResponse n m q budget v p ⊆
      divisibleAtMostAllocation n m q := by
  intro x hx i
  exact (divisibleCheapestDemand_subset_demand m q budget (v i) p
    (hx i)).1.1

theorem divisibleMarketResponse_nonempty
    (n m : ℕ) (q budget cap : ℝ)
    (hq : 0 ≤ q) (hbudget : 0 ≤ budget) (hcap : 0 ≤ cap)
    (v : Fin n → Fin m → ℝ)
    (state : (Fin m → ℝ) × (Fin n → Fin m → ℝ)) :
    (divisibleMarketResponse n m q budget cap v state).Nonempty := by
  obtain ⟨p, hp⟩ := divisiblePriceBestResponse_nonempty m cap hcap
    (divisibleExcess state.2)
  obtain ⟨x, hx⟩ := divisibleCheapestAllocationResponse_nonempty
    n m q budget hq hbudget v state.1
  exact ⟨(p, x), hp, hx⟩

theorem divisibleMarketResponse_convex
    (n m : ℕ) (q budget cap : ℝ)
    (v : Fin n → Fin m → ℝ)
    (state : (Fin m → ℝ) × (Fin n → Fin m → ℝ)) :
    Convex ℝ (divisibleMarketResponse n m q budget cap v state) :=
  (divisiblePriceBestResponse_convex m cap (divisibleExcess state.2)).prod
    (divisibleCheapestAllocationResponse_convex n m q budget v state.1)

theorem divisibleMarketResponse_subset_domain
    (n m : ℕ) (q budget cap : ℝ)
    (v : Fin n → Fin m → ℝ)
    (state : (Fin m → ℝ) × (Fin n → Fin m → ℝ)) :
    divisibleMarketResponse n m q budget cap v state ⊆
      divisibleMarketDomain n m q cap := by
  intro t ht
  exact ⟨(divisiblePriceBestResponse_subset_box m cap
      (divisibleExcess state.2)) ht.1,
    (divisibleCheapestAllocationResponse_subset_domain n m q budget v state.1) ht.2⟩

end FairDivision.FE
