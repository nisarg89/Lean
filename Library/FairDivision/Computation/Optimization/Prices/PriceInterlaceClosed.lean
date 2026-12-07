import FairDivision.Computation.Optimization.Prices.PriceInterlacing

/-!
# Closedness of signed price interlacing

For fixed allocations and a fixed finite index range, signed-prefix
interlacing is a closed condition on the item-price vector. This lets
interlacing pass from regularized score maximizers to a limiting price.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The two signed shifted-prefix comparisons needed by common intervals. -/
def SignedPriceInterlaces {n m : ℕ}
    (A B : Allocation n m) (r : ℕ) (p : Fin m → ℝ) : Prop :=
  ∀ i : Fin n, ∀ k : ℕ, k < r →
    (prefixBest p (bundle A i) (k + 2) -
        prefixBest p (bundle A i) (k + 1) ≤
      prefixBest p (bundle B i) (k + 1) -
        prefixBest p (bundle B i) k) ∧
    (prefixBest (fun g => -p g) (bundle B i) (k + 2) -
        prefixBest (fun g => -p g) (bundle B i) (k + 1) ≤
      prefixBest (fun g => -p g) (bundle A i) (k + 1) -
        prefixBest (fun g => -p g) (bundle A i) k)

theorem scoreMax_signedPriceInterlaces {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (p : Fin m → ℝ) (eps : ℝ) (heps : 0 < eps)
    (A B : Allocation n m)
    (hA : IsScoreMax v α p eps A)
    (hB : IsScoreMax v α p eps B) :
    SignedPriceInterlaces A B (m / n + 1) p := by
  intro i k hk
  have hkr : k ∈ Finset.range (m / n + 1) := Finset.mem_range.mpr hk
  have h := score_maximizers_price_interlace v α p eps heps A B hA hB i k hkr
  exact ⟨h.1.1, h.2.2⟩

theorem signedPriceInterlaces_isClosed {n m : ℕ}
    (A B : Allocation n m) (r : ℕ) :
    IsClosed {p : Fin m → ℝ | SignedPriceInterlaces A B r p} := by
  let negPrices : (Fin m → ℝ) → (Fin m → ℝ) :=
    fun p g => -p g
  have hneg : Continuous negPrices := by
    apply continuous_pi
    intro g
    exact (continuous_apply g).neg
  have hClosed (i : Fin n) (k : ℕ) :
      IsClosed {p : Fin m → ℝ |
        k < r →
          (prefixBest p (bundle A i) (k + 2) -
              prefixBest p (bundle A i) (k + 1) ≤
            prefixBest p (bundle B i) (k + 1) -
              prefixBest p (bundle B i) k) ∧
          (prefixBest (fun g => -p g) (bundle B i) (k + 2) -
              prefixBest (fun g => -p g) (bundle B i) (k + 1) ≤
            prefixBest (fun g => -p g) (bundle A i) (k + 1) -
              prefixBest (fun g => -p g) (bundle A i) k)} := by
    by_cases hk : k < r
    · have hp := isClosed_le
        ((prefixBest_continuous (bundle A i) (k + 2)).sub
          (prefixBest_continuous (bundle A i) (k + 1)))
        ((prefixBest_continuous (bundle B i) (k + 1)).sub
          (prefixBest_continuous (bundle B i) k))
      have hn := isClosed_le
        (((prefixBest_continuous (bundle B i) (k + 2)).comp hneg).sub
          ((prefixBest_continuous (bundle B i) (k + 1)).comp hneg))
        (((prefixBest_continuous (bundle A i) (k + 1)).comp hneg).sub
          ((prefixBest_continuous (bundle A i) k).comp hneg))
      simpa [hk, Set.ofPred_and, negPrices, Function.comp_def] using hp.inter hn
    · simp [hk]
  simpa only [SignedPriceInterlaces, Set.setOf_forall] using
    (isClosed_iInter fun i : Fin n =>
      isClosed_iInter fun k : ℕ => hClosed i k)

end FairDivision.Optimization
