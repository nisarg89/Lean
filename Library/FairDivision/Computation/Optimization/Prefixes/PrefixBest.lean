import FairDivision.Definitions

/-!
# Finite prefix sums of signed prices

The sum of the largest `ℓ` positive entries in a bundle equals the maximum
price sum over subbundles of size at most `ℓ`. The same construction applied
to negated prices gives the manuscript's negative-magnitude profile. This
finite-max representation makes continuity in prices immediate.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Candidate subbundles for a prefix of length at most `ℓ`. -/
def prefixCandidates {m : ℕ} (X : Finset (Fin m)) (ℓ : ℕ) :
    Finset (Finset (Fin m)) :=
  X.powerset.filter (fun S => S.card ≤ ℓ)

theorem prefixCandidates_nonempty {m : ℕ}
    (X : Finset (Fin m)) (ℓ : ℕ) :
    (prefixCandidates X ℓ).Nonempty := by
  refine ⟨∅, ?_⟩
  simp [prefixCandidates]

/-- Best sum attainable from at most `ℓ` items of a bundle. -/
noncomputable def prefixBest {m : ℕ} (p : Fin m → ℝ)
    (X : Finset (Fin m)) (ℓ : ℕ) : ℝ :=
  (prefixCandidates X ℓ).sup' (prefixCandidates_nonempty X ℓ)
    (fun S => ∑ g ∈ S, p g)

/-- The empty subbundle shows every prefix value is nonnegative. -/
theorem prefixBest_nonneg {m : ℕ} (p : Fin m → ℝ)
    (X : Finset (Fin m)) (ℓ : ℕ) :
    0 ≤ prefixBest p X ℓ := by
  unfold prefixBest
  rw [Finset.le_sup'_iff]
  refine ⟨∅, ?_, ?_⟩
  · simp [prefixCandidates]
  · simp

/-- The finite prefix maximum varies continuously with the item prices. -/
theorem prefixBest_continuous {m : ℕ}
    (X : Finset (Fin m)) (ℓ : ℕ) :
    Continuous (fun p : Fin m → ℝ => prefixBest p X ℓ) := by
  unfold prefixBest
  exact Continuous.finset_sup'_apply (prefixCandidates_nonempty X ℓ)
    (fun S _ => continuous_finsetSum _
      (fun g _ => continuous_apply g))

/-- A coordinatewise upper bound gives a prefix bound proportional to
its maximum length. -/
theorem prefixBest_le {m : ℕ} (p : Fin m → ℝ)
    (X : Finset (Fin m)) (ℓ : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hp : ∀ g, p g ≤ M) :
    prefixBest p X ℓ ≤ (ℓ : ℝ) * M := by
  unfold prefixBest
  apply Finset.sup'_le
  intro S hS
  have hcard : S.card ≤ ℓ :=
    (Finset.mem_filter.mp hS).2
  calc
    (∑ g ∈ S, p g) ≤ ∑ g ∈ S, M := by
      apply Finset.sum_le_sum
      intro g _
      exact hp g
    _ = (S.card : ℝ) * M := by simp
    _ ≤ (ℓ : ℝ) * M := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM

end FairDivision.Optimization
