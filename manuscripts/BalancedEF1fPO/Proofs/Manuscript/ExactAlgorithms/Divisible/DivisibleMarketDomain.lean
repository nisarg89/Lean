import FairDivision.Markets.FiniteAllocations.DivisibleAtMostRow
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisiblePriceBestResponse

/-!
# Compact convex joint pseudo-market domain

The fixed-point state contains a common price vector and one at-most-mass
bundle for each agent. The finite product is compact, convex, and nonempty.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every agent holds a nonnegative row of mass at most `q`. -/
def divisibleAtMostAllocation (n m : ℕ) (q : ℝ) :
    Set (Fin n → Fin m → ℝ) :=
  {x | ∀ i, x i ∈ divisibleAtMostRow m q}

/-- Price and allocation state space for joint Kakutani. -/
def divisibleMarketDomain (n m : ℕ) (q cap : ℝ) :
    Set ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) :=
  FairDivision.Topology.finitePriceBox m cap ×ˢ divisibleAtMostAllocation n m q

theorem divisibleAtMostAllocation_nonempty (n m : ℕ) (q : ℝ)
    (hq : 0 ≤ q) : (divisibleAtMostAllocation n m q).Nonempty := by
  refine ⟨0, ?_⟩
  intro i
  exact ⟨fun _ => le_refl _, by simpa using hq⟩

theorem divisibleAtMostAllocation_isCompact (n m : ℕ) (q : ℝ)
    (hq : 0 ≤ q) : IsCompact (divisibleAtMostAllocation n m q) := by
  have h : IsCompact (Set.pi Set.univ
      (fun _ : Fin n => divisibleAtMostRow m q)) :=
    isCompact_univ_pi (fun _ => divisibleAtMostRow_isCompact m q hq)
  convert h using 1 <;> ext x <;> simp [divisibleAtMostAllocation]

theorem divisibleAtMostAllocation_convex (n m : ℕ) (q : ℝ) :
    Convex ℝ (divisibleAtMostAllocation n m q) := by
  intro x hx y hy a b ha hb hab i
  exact (divisibleAtMostRow_convex m q) (hx i) (hy i) ha hb hab

theorem divisibleMarketDomain_nonempty (n m : ℕ) (q cap : ℝ)
    (hq : 0 ≤ q) (hcap : 0 ≤ cap) :
    (divisibleMarketDomain n m q cap).Nonempty := by
  refine ⟨(0, 0), ?_, ?_⟩
  · intro g _
    exact ⟨le_refl _, hcap⟩
  · intro i
    exact ⟨fun _ => le_refl _, by simpa using hq⟩

theorem divisibleMarketDomain_isCompact (n m : ℕ) (q cap : ℝ)
    (hq : 0 ≤ q) : IsCompact (divisibleMarketDomain n m q cap) :=
  (FairDivision.Topology.finitePriceBox_isCompact m cap).prod
    (divisibleAtMostAllocation_isCompact n m q hq)

theorem divisibleMarketDomain_convex (n m : ℕ) (q cap : ℝ) :
    Convex ℝ (divisibleMarketDomain n m q cap) :=
  (FairDivision.Topology.finitePriceBox_convex m cap).prod
    (divisibleAtMostAllocation_convex n m q)

end FairDivision.FE
