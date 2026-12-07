import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.FiniteCommonPriceIntervals
import BalancedEF1fPO.Proofs.Manuscript.Verification.Rational.FiniteRowSlack

/-!
# Common finite-slack price intervals for FE witnesses

This is the Section 4 reuse of the Section 3 signed-price interlacing
argument. The finite duality gap replaces complementary slackness:
`ξᵢ < -δ` still forces every witness bundle of agent `i` to be short.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

theorem exists_common_finite_witness_price_intervals_nonzero {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hmod : m % n ≠ 0)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (B : Fin n → BalancedAllocation n m)
    (hd : DualFeasible v α ξ p)
    (δ : ℝ)
    (hGap : ∀ a : Fin n, balancedDualObjective ξ p -
      weightedWelfare v α (integralFractional (B a).1) ≤ δ)
    (hPos : ∀ a b i : Fin n, ∀ k < m / n,
      finitePrefixBest p (bundle (B a).1 i) (k + 2) -
          finitePrefixBest p (bundle (B a).1 i) (k + 1) ≤
        finitePrefixBest p (bundle (B b).1 i) (k + 1) -
          finitePrefixBest p (bundle (B b).1 i) k)
    (hNeg : ∀ a b i : Fin n, ∀ k < m / n,
      finitePrefixBest (fun g => -p g) (bundle (B b).1 i) (k + 2) -
          finitePrefixBest (fun g => -p g) (bundle (B b).1 i) (k + 1) ≤
        finitePrefixBest (fun g => -p g) (bundle (B a).1 i) (k + 1) -
          finitePrefixBest (fun g => -p g) (bundle (B a).1 i) k) :
    ∃ β : Fin n → ℝ, ∀ a i : Fin n,
      priceLowerEndpoint (m / n) p (bundle (B a).1 i) ≤ β i ∧
        β i ≤ finitePriceUpperEndpoint (m / n) δ (ξ i) p (bundle (B a).1 i) := by
  classical
  have hInterval (i : Fin n) : ∃ βi : ℝ, ∀ a : Fin n,
      priceLowerEndpoint (m / n) p (bundle (B a).1 i) ≤ βi ∧
        βi ≤ finitePriceUpperEndpoint (m / n) δ (ξ i) p (bundle (B a).1 i) := by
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
    have hSize : ∀ X ∈ W, X.card = m / n ∨ X.card = m / n + 1 := by
      intro X hX
      obtain ⟨a, rfl⟩ := hMember X hX
      rcases (B a).2 i with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [upperSize, hmod] using h)
    have hShort : ξ i < -δ → ∀ X ∈ W, X.card = m / n := by
      intro hξ X hX
      obtain ⟨a, rfl⟩ := hMember X hX
      exact short_bundle_of_row_potential_lt_neg_slack
        hmod v α ξ p (B a) hd δ (hGap a) i hξ
    have hPosW : ∀ A ∈ W, ∀ C ∈ W, ∀ k < m / n,
        finitePrefixBest p A (k + 2) - finitePrefixBest p A (k + 1) ≤
          finitePrefixBest p C (k + 1) - finitePrefixBest p C k := by
      intro A hA C hC k hk
      obtain ⟨a, rfl⟩ := hMember A hA
      obtain ⟨b, rfl⟩ := hMember C hC
      exact hPos a b i k hk
    have hNegW : ∀ A ∈ W, ∀ C ∈ W, ∀ k < m / n,
        finitePrefixBest (fun g => -p g) C (k + 2) -
            finitePrefixBest (fun g => -p g) C (k + 1) ≤
          finitePrefixBest (fun g => -p g) A (k + 1) -
            finitePrefixBest (fun g => -p g) A k := by
      intro A hA C hC k hk
      obtain ⟨a, rfl⟩ := hMember A hA
      obtain ⟨b, rfl⟩ := hMember C hC
      exact hNeg a b i k hk
    obtain ⟨βi, hβi⟩ := exists_common_finite_price_interval
      (m / n) δ (ξ i) p W hW hNonempty hSize hShort hPosW hNegW
    refine ⟨βi, ?_⟩
    intro a
    exact hβi _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  refine ⟨fun i => (hInterval i).choose, ?_⟩
  intro a i
  exact (hInterval i).choose_spec a


end FairDivision.FE
