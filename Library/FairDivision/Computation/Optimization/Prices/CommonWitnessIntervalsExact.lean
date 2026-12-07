import FairDivision.Computation.Optimization.Prices.CommonPriceIntervalsExact
import FairDivision.Computation.Optimization.Prices.FairnessPriceComparisonExact

/-!
# Common deletion intervals for exact-balance witnesses

When the item count is divisible by the agent count, all KKM witness
bundles have the same size and the signed-prefix endpoint theorem gives
one price representative per agent without private zero padding.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem exists_common_witness_price_intervals_exact {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hmod : m % n = 0)
    (p : Fin m → ℝ) (B : Fin n → BalancedAllocation n m)
    (hPos : ∀ a b i : Fin n, ∀ k < m / n - 1,
      finitePrefixBest p (bundle (B a).1 i) (k + 2) -
          finitePrefixBest p (bundle (B a).1 i) (k + 1) ≤
        finitePrefixBest p (bundle (B b).1 i) (k + 1) -
          finitePrefixBest p (bundle (B b).1 i) k)
    (hNeg : ∀ a b i : Fin n, ∀ k < m / n - 1,
      finitePrefixBest (fun g => -p g) (bundle (B b).1 i) (k + 2) -
          finitePrefixBest (fun g => -p g) (bundle (B b).1 i) (k + 1) ≤
        finitePrefixBest (fun g => -p g) (bundle (B a).1 i) (k + 1) -
          finitePrefixBest (fun g => -p g) (bundle (B a).1 i) k) :
    ∃ β : Fin n → ℝ, ∀ a i : Fin n,
      exactPriceLower p (bundle (B a).1 i) ≤ β i ∧
        β i ≤ exactPriceUpper p (bundle (B a).1 i) := by
  classical
  have hInterval (i : Fin n) : ∃ βi : ℝ, ∀ a : Fin n,
      exactPriceLower p (bundle (B a).1 i) ≤ βi ∧
        βi ≤ exactPriceUpper p (bundle (B a).1 i) := by
    let W : Finset (Finset (Fin m)) :=
      Finset.univ.image (fun a : Fin n => bundle (B a).1 i)
    let a₀ : Fin n := ⟨0, hn⟩
    have hW : W.Nonempty := ⟨bundle (B a₀).1 i,
      Finset.mem_image.mpr ⟨a₀, Finset.mem_univ _, rfl⟩⟩
    have hMember (X : Finset (Fin m)) (hX : X ∈ W) :
        ∃ a : Fin n, X = bundle (B a).1 i := by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hX
      exact ⟨a, ha.symm⟩
    have hNonempty : ∀ X ∈ W, X.Nonempty := by
      intro X hX
      obtain ⟨a, rfl⟩ := hMember X hX
      exact balanced_bundle_nonempty hn hmn (B a).1 (B a).2 i
    have hCard : ∀ X ∈ W, X.card = m / n := by
      intro X hX
      obtain ⟨a, rfl⟩ := hMember X hX
      rcases (B a).2 i with h | h
      · exact h
      · simpa [upperSize, hmod] using h
    have hPosW : ∀ A ∈ W, ∀ C ∈ W, ∀ k < m / n - 1,
        finitePrefixBest p A (k + 2) - finitePrefixBest p A (k + 1) ≤
          finitePrefixBest p C (k + 1) - finitePrefixBest p C k := by
      intro A hA C hC k hk
      obtain ⟨a, rfl⟩ := hMember A hA
      obtain ⟨b, rfl⟩ := hMember C hC
      exact hPos a b i k hk
    have hNegW : ∀ A ∈ W, ∀ C ∈ W, ∀ k < m / n - 1,
        finitePrefixBest (fun g => -p g) C (k + 2) -
            finitePrefixBest (fun g => -p g) C (k + 1) ≤
          finitePrefixBest (fun g => -p g) A (k + 1) -
            finitePrefixBest (fun g => -p g) A k := by
      intro A hA C hC k hk
      obtain ⟨a, rfl⟩ := hMember A hA
      obtain ⟨b, rfl⟩ := hMember C hC
      exact hNeg a b i k hk
    obtain ⟨βi, hβi⟩ := exists_common_exact_price_interval
      (m / n) p W hW hNonempty hCard hPosW hNegW
    refine ⟨βi, ?_⟩
    intro a
    exact hβi _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  refine ⟨fun i => (hInterval i).choose, ?_⟩
  intro a i
  exact (hInterval i).choose_spec a

end FairDivision.Optimization
