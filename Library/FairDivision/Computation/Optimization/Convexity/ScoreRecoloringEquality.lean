import FairDivision.Computation.Optimization.Convexity.ScoreMax

/-!
# Equality forced by score-maximizing recolorings

When a recoloring preserves the sum of weighted welfare and weakly
raises every signed price-prefix sum, score maximality makes each of
those prefix comparisons an equality. This is the optimization part of
the price-interlacing argument; the graph recoloring is separate.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Pairwise prefix value for two allocations, at a fixed agent and length. -/
noncomputable def pairedPrefix {n m : ℕ}
    (p : Fin m → ℝ) (A B : Allocation n m)
    (i : Fin n) (ℓ : ℕ) : ℝ :=
  prefixBest p (bundle A i) ℓ + prefixBest p (bundle B i) ℓ

/-- Weighted-welfare conservation and score maximality force equality of
the total price-prefix perturbation. -/
theorem pricePrefixPotential_eq_of_score_max_recoloring {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (p : Fin m → ℝ) (eps : ℝ) (heps : 0 < eps)
    (A B C D : Allocation n m)
    (hA : IsScoreMax v α p eps A)
    (hB : IsScoreMax v α p eps B)
    (hC : IsBalanced C) (hD : IsBalanced D)
    (hW : weightedWelfare v α (integralFractional A) +
      weightedWelfare v α (integralFractional B) =
      weightedWelfare v α (integralFractional C) +
      weightedWelfare v α (integralFractional D))
    (hP : pricePrefixPotential p A + pricePrefixPotential p B ≤
      pricePrefixPotential p C + pricePrefixPotential p D) :
    pricePrefixPotential p A + pricePrefixPotential p B =
      pricePrefixPotential p C + pricePrefixPotential p D := by
  have hCA := hA.2 C hC
  have hDB := hB.2 D hD
  unfold balancedScore at hCA hDB
  have hmul : eps * (pricePrefixPotential p C + pricePrefixPotential p D) ≤
      eps * (pricePrefixPotential p A + pricePrefixPotential p B) := by
    nlinarith [hW]
  have hback : pricePrefixPotential p C + pricePrefixPotential p D ≤
      pricePrefixPotential p A + pricePrefixPotential p B :=
    le_of_mul_le_mul_left hmul heps
  exact le_antisymm hP hback

/-- If every positive- and negative-sign prefix weakly improves in a
recoloring, equality of total prefix potential makes every one of the
individual comparisons exact. -/
theorem pairedPrefix_eq_of_pricePotential_eq {n m : ℕ}
    (p : Fin m → ℝ) (A B C D : Allocation n m)
    (hplus : ∀ i : Fin n, ∀ t ∈ Finset.range (m / n + 1),
      pairedPrefix p A B i (t + 1) ≤ pairedPrefix p C D i (t + 1))
    (hminus : ∀ i : Fin n, ∀ t ∈ Finset.range (m / n + 1),
      pairedPrefix (fun g => -p g) A B i (t + 1) ≤
        pairedPrefix (fun g => -p g) C D i (t + 1))
    (hPeq : pricePrefixPotential p A + pricePrefixPotential p B =
      pricePrefixPotential p C + pricePrefixPotential p D) :
    ∀ i : Fin n, ∀ t ∈ Finset.range (m / n + 1),
      pairedPrefix p A B i (t + 1) = pairedPrefix p C D i (t + 1) ∧
      pairedPrefix (fun g => -p g) A B i (t + 1) =
        pairedPrefix (fun g => -p g) C D i (t + 1) := by
  let f (i : Fin n) (t : ℕ) :=
    pairedPrefix p A B i (t + 1) +
      pairedPrefix (fun g => -p g) A B i (t + 1)
  let g (i : Fin n) (t : ℕ) :=
    pairedPrefix p C D i (t + 1) +
      pairedPrefix (fun g => -p g) C D i (t + 1)
  have hfg (i : Fin n) (t : ℕ)
      (ht : t ∈ Finset.range (m / n + 1)) : f i t ≤ g i t := by
    dsimp [f, g]
    exact add_le_add (hplus i t ht) (hminus i t ht)
  have hsum : (∑ i : Fin n, ∑ t ∈ Finset.range (m / n + 1), f i t) =
      ∑ i : Fin n, ∑ t ∈ Finset.range (m / n + 1), g i t := by
    simpa [f, g, pairedPrefix, pricePrefixPotential,
      signedPrefixPotential, Finset.sum_add_distrib,
      add_assoc, add_left_comm, add_comm] using hPeq
  have houter (i : Fin n) :
      (∑ t ∈ Finset.range (m / n + 1), f i t) ≤
        ∑ t ∈ Finset.range (m / n + 1), g i t := by
    exact Finset.sum_le_sum (fun t ht => hfg i t ht)
  have houterEq (i : Fin n) :
      (∑ t ∈ Finset.range (m / n + 1), f i t) =
        ∑ t ∈ Finset.range (m / n + 1), g i t :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => houter i)).mp hsum i
      (Finset.mem_univ i)
  intro i t ht
  have hfgEq : f i t = g i t :=
    (Finset.sum_eq_sum_iff_of_le (fun t ht => hfg i t ht)).mp
      (houterEq i) t ht
  dsimp [f, g] at hfgEq
  constructor
  · have hm := hminus i t ht
    have hp := hplus i t ht
    linarith
  · have hm := hminus i t ht
    have hp := hplus i t ht
    linarith

end FairDivision.Optimization
