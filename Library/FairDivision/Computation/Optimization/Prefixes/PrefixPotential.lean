import FairDivision.Computation.Optimization.Prefixes.PrefixBest
import FairDivision.Computation.Optimization.Convexity.Welfare

/-!
# Price-prefix perturbation for balanced allocations

The two signs of item prices are handled by the same finite prefix maximum,
using `p` and `-p`. The manuscript sums these prefixes for lengths
`1,...,⌊m/n⌋+1` over all agents.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Sum of positive-price and negative-magnitude prefixes for one bundle. -/
noncomputable def signedPrefixPotential {m : ℕ}
    (p : Fin m → ℝ) (X : Finset (Fin m)) (r : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (r + 1),
    (prefixBest p X (t + 1) + prefixBest (fun g => -p g) X (t + 1))

/-- The manuscript's price-prefix perturbation of an allocation. -/
noncomputable def pricePrefixPotential {n m : ℕ}
    (p : Fin m → ℝ) (A : Allocation n m) : ℝ :=
  ∑ i : Fin n, signedPrefixPotential p (bundle A i) (m / n)

/-- Every prefix contribution is nonnegative. -/
theorem signedPrefixPotential_nonneg {m : ℕ}
    (p : Fin m → ℝ) (X : Finset (Fin m)) (r : ℕ) :
    0 ≤ signedPrefixPotential p X r := by
  unfold signedPrefixPotential
  apply Finset.sum_nonneg
  intro t _
  exact add_nonneg (prefixBest_nonneg p X (t + 1))
    (prefixBest_nonneg (fun g => -p g) X (t + 1))

theorem pricePrefixPotential_nonneg {n m : ℕ}
    (p : Fin m → ℝ) (A : Allocation n m) :
    0 ≤ pricePrefixPotential p A := by
  unfold pricePrefixPotential
  exact Finset.sum_nonneg (fun i _ =>
    signedPrefixPotential_nonneg p (bundle A i) (m / n))

/-- An instance-dependent upper bound for the perturbation at price radius
`M`. -/
def pricePrefixBound (n m : ℕ) (M : ℝ) : ℝ :=
  ∑ _i : Fin n, ∑ t ∈ Finset.range (m / n + 1),
    (2 : ℝ) * ((t + 1 : ℕ) : ℝ) * M

theorem pricePrefixPotential_le_bound {n m : ℕ}
    (p : Fin m → ℝ) (A : Allocation n m)
    (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ g, |p g| ≤ M) :
    pricePrefixPotential p A ≤ pricePrefixBound n m M := by
  unfold pricePrefixPotential pricePrefixBound signedPrefixPotential
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro t _
  have hpplus : ∀ g, p g ≤ M := fun g => (abs_le.mp (hp g)).2
  have hpminus : ∀ g, -p g ≤ M := by
    intro g
    have h := (abs_le.mp (hp g)).1
    linarith
  have hplus := prefixBest_le p (bundle A i) (t + 1) M hM hpplus
  have hminus := prefixBest_le (fun g => -p g)
    (bundle A i) (t + 1) M hM hpminus
  linarith

/-- The price-prefix perturbation is continuous in the finite price vector. -/
theorem signedPrefixPotential_continuous {m : ℕ}
    (X : Finset (Fin m)) (r : ℕ) :
    Continuous (fun p : Fin m → ℝ => signedPrefixPotential p X r) := by
  have hneg : Continuous (fun p : Fin m → ℝ => fun g => -p g) := by
    exact continuous_pi (fun g => (continuous_apply g).neg)
  unfold signedPrefixPotential
  apply continuous_finsetSum
  intro t _
  exact (prefixBest_continuous X (t + 1)).add
    ((prefixBest_continuous X (t + 1)).comp hneg)

theorem pricePrefixPotential_continuous {n m : ℕ}
    (A : Allocation n m) :
    Continuous (fun p : Fin m → ℝ => pricePrefixPotential p A) := by
  unfold pricePrefixPotential
  exact continuous_finsetSum _ (fun i _ =>
    signedPrefixPotential_continuous (bundle A i) (m / n))

end FairDivision.Optimization
