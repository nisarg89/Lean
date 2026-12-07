import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteBoundaryItemFlow

/-!
# Exact off-diagonal count in the finite FE boundary argument

Self-flow is zero, so a missing-coordinate row has only `n-1` possible
incoming edges. The manuscript's H/K margin relies on this exact count.

-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The shifted finite-flow divergence at a missing coordinate is positive
under the manuscript's H/K margin. -/
theorem outside_shifted_divergence_positive_item {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (V ρ γ ε δ : ℝ) (hV : 0 ≤ V)
    (hitem : ∀ a g, |v a g| ≤ V)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hρUpper : (n : ℝ) * ρ < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n)) (i : Fin n)
    (hi : w.1 i = 0)
    (p : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ g, |p g| ≤ M)
    (hscore : IsScoreMax v (simplexWeights ρ w) p ε A.1)
    (hmargin :
      ((n - 1 : ℕ) : ℝ) *
          (ε * pricePrefixBound n m M +
            ρ * (2 * (((m / n : ℕ) : ℝ) + 1) * V)) + 4 * δ <
        γ * (1 / (n : ℝ) - ρ) -
          ρ * (2 * (((m / n : ℕ) : ℝ) + 2) * V)) :
    0 < orderedFlowDivergence
      (shiftedFairnessFlow (simplexWeights ρ w)
        (fun X i j => fairnessResidual hn hmn v X i j) γ δ)
      A i := by
  obtain ⟨a, ha⟩ := exists_simplex_coordinate_ge_inv hn w
  have hout := outside_outgoing_flow_ge_item hn hmn v V ρ γ
    hV hitem hρ hγ hρUpper A w i a hi ha
  have houtshift := fairnessFlow_le_shiftedFairnessFlow_add
    hn hmn v ρ γ δ hδ A w i a
  let F := shiftedFairnessFlow (simplexWeights ρ w)
    (fun X i j => fairnessResidual hn hmn v X i j) γ δ
  have houtsum : F A i a ≤ ∑ j : Fin n, F A i j :=
    Finset.single_le_sum
      (fun j _ => shiftedFairnessFlow_nonneg
        (simplexWeights ρ w)
        (fun X i j => fairnessResidual hn hmn v X i j)
        γ δ A i j)
      (Finset.mem_univ a)
  let C : ℝ := ε * pricePrefixBound n m M +
    ρ * (2 * (((m / n : ℕ) : ℝ) + 1) * V)
  have hCnon : 0 ≤ C := by
    dsimp [C]
    have hprefix := pricePrefixBound_nonneg n m M hM
    positivity
  have hincoming (k : Fin n) (hki : k ≠ i) : F A k i ≤ C := by
    calc
      F A k i ≤ fairnessFlow hn hmn v ρ γ A w k i :=
        shiftedFairnessFlow_le_fairnessFlow
          hn hmn v ρ γ δ hδ A w k i
      _ ≤ C := outside_incoming_flow_le_item hn hmn v V ρ γ ε
        hV hitem hρ hγ hρUpper hε A w i k hi hki
        p M hM hp hscore
  have hself : F A i i = 0 := by
    simp [F, shiftedFairnessFlow]
  have hsplit := Finset.sum_erase_add
    (Finset.univ : Finset (Fin n)) (fun k => F A k i) (Finset.mem_univ i)
  have hinsum : (∑ k : Fin n, F A k i) ≤
      ((n - 1 : ℕ) : ℝ) * C := by
    have hcard : ((Finset.univ.erase i).card : ℝ) =
        ((n - 1 : ℕ) : ℝ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
      simp
    calc
      (∑ k : Fin n, F A k i) =
          ∑ k ∈ (Finset.univ.erase i), F A k i := by
        simpa [hself] using hsplit.symm
      _ ≤ ∑ _k ∈ (Finset.univ.erase i), C := by
        apply Finset.sum_le_sum
        intro k hk
        exact hincoming k (Finset.ne_of_mem_erase hk)
      _ = ((n - 1 : ℕ) : ℝ) * C := by
        simp [hcard]
  change 0 < (∑ j : Fin n, F A i j) -
    (∑ k : Fin n, F A k i)
  dsimp [C] at hinsum
  linarith

/-- Any least-divergence label lies in the simplex support under the
item-wise manuscript margin. -/
theorem minimum_shifted_divergence_has_support_item {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (V ρ γ ε δ : ℝ) (hV : 0 ≤ V)
    (hitem : ∀ a g, |v a g| ≤ V)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hρUpper : (n : ℝ) * ρ < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n))
    (p : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ g, |p g| ≤ M)
    (hscore : IsScoreMax v (simplexWeights ρ w) p ε A.1)
    (hmargin :
      ((n - 1 : ℕ) : ℝ) *
          (ε * pricePrefixBound n m M +
            ρ * (2 * (((m / n : ℕ) : ℝ) + 1) * V)) + 4 * δ <
        γ * (1 / (n : ℝ) - ρ) -
          ρ * (2 * (((m / n : ℕ) : ℝ) + 2) * V))
    (i : Fin n)
    (hmin : ∀ k,
      orderedFlowDivergence
        (shiftedFairnessFlow (simplexWeights ρ w)
          (fun X i j => fairnessResidual hn hmn v X i j) γ δ)
        A i ≤
      orderedFlowDivergence
        (shiftedFairnessFlow (simplexWeights ρ w)
          (fun X i j => fairnessResidual hn hmn v X i j) γ δ)
        A k) :
    w.1 i ≠ 0 := by
  let F := shiftedFairnessFlow (simplexWeights ρ w)
    (fun X i j => fairnessResidual hn hmn v X i j) γ δ
  let d : Fin n → ℝ := orderedFlowDivergence F A
  have hsum : (∑ k : Fin n, d k) = 0 :=
    sum_orderedFlowDivergence_eq_zero F A
  have hnonpos : d i ≤ 0 := by
    by_contra hnot
    have hi : 0 < d i := lt_of_not_ge hnot
    have hall (k : Fin n) : 0 < d k := lt_of_lt_of_le hi (hmin k)
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hpositive : 0 < ∑ k : Fin n, d k :=
      Finset.sum_pos (fun k _ => hall k) Finset.univ_nonempty
    linarith
  intro hi
  have hpos := outside_shifted_divergence_positive_item hn hmn v
    V ρ γ ε δ hV hitem hρ hγ hρUpper hε hδ A w i hi
    p M hM hp hscore hmargin
  exact (not_lt_of_ge hnonpos) hpos


/-- Claim 3's literal quantitative boundary conclusion, using the retained
per-item outgoing and incoming estimates and the paper's numerical budgets.
The epsilon-prefix hypothesis is weakened from equality to an upper bound. -/
theorem outside_shifted_divergence_ge_five_eighths_item {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (V ρ γ ε δ : ℝ) (hV : 0 ≤ V)
    (hitem : ∀ a g, |v a g| ≤ V)
    (hρ : 0 ≤ ρ) (hγ : 0 < γ)
    (hρUpper : (n : ℝ) * ρ < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n)) (i : Fin n) (hi : w.1 i = 0)
    (p : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ g, |p g| ≤ M)
    (hscore : IsScoreMax v (simplexWeights ρ w) p ε A.1)
    (hprefix : ε * pricePrefixBound n m M ≤ δ / 2)
    (hρbudget : ρ *
      (γ + 2 * (((m / n : ℕ) : ℝ) + 2) * V +
        ((n - 1 : ℕ) : ℝ) * (2 * (((m / n : ℕ) : ℝ) + 1) * V)) ≤
      γ / (4 * (n : ℝ)))
    (hδbudget : ((n : ℝ) + 3) * δ ≤ γ / (8 * (n : ℝ))) :
    5 * γ / (8 * (n : ℝ)) ≤
      orderedFlowDivergence
        (shiftedFairnessFlow (simplexWeights ρ w)
          (fun X i j => fairnessResidual hn hmn v X i j) γ δ) A i ∧
    0 < 5 * γ / (8 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpositive : 0 < 5 * γ / (8 * (n : ℝ)) := by positivity
  refine ⟨?_, hpositive⟩
  obtain ⟨a, ha⟩ := exists_simplex_coordinate_ge_inv hn w
  have hout := outside_outgoing_flow_ge_item hn hmn v V ρ γ
    hV hitem hρ hγ.le hρUpper A w i a hi ha
  have houtshift := fairnessFlow_le_shiftedFairnessFlow_add
    hn hmn v ρ γ δ hδ A w i a
  let F := shiftedFairnessFlow (simplexWeights ρ w)
    (fun X i j => fairnessResidual hn hmn v X i j) γ δ
  have houtsum : F A i a ≤ ∑ j : Fin n, F A i j :=
    Finset.single_le_sum
      (fun j _ => shiftedFairnessFlow_nonneg
        (simplexWeights ρ w)
        (fun X i j => fairnessResidual hn hmn v X i j)
        γ δ A i j)
      (Finset.mem_univ a)
  let C : ℝ := ε * pricePrefixBound n m M +
    ρ * (2 * (((m / n : ℕ) : ℝ) + 1) * V)
  have hCnon : 0 ≤ C := by
    dsimp [C]
    have hprefix := pricePrefixBound_nonneg n m M hM
    positivity
  have hincoming (k : Fin n) (hki : k ≠ i) : F A k i ≤ C := by
    calc
      F A k i ≤ fairnessFlow hn hmn v ρ γ A w k i :=
        shiftedFairnessFlow_le_fairnessFlow
          hn hmn v ρ γ δ hδ A w k i
      _ ≤ C := outside_incoming_flow_le_item hn hmn v V ρ γ ε
        hV hitem hρ hγ.le hρUpper hε A w i k hi hki
        p M hM hp hscore
  have hself : F A i i = 0 := by
    simp [F, shiftedFairnessFlow]
  have hsplit := Finset.sum_erase_add
    (Finset.univ : Finset (Fin n)) (fun k => F A k i) (Finset.mem_univ i)
  have hinsum : (∑ k : Fin n, F A k i) ≤
      ((n - 1 : ℕ) : ℝ) * C := by
    have hcard : ((Finset.univ.erase i).card : ℝ) =
        ((n - 1 : ℕ) : ℝ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
      simp
    calc
      (∑ k : Fin n, F A k i) =
          ∑ k ∈ (Finset.univ.erase i), F A k i := by
        simpa [hself] using hsplit.symm
      _ ≤ ∑ _k ∈ (Finset.univ.erase i), C := by
        apply Finset.sum_le_sum
        intro k hk
        exact hincoming k (Finset.ne_of_mem_erase hk)
      _ = ((n - 1 : ℕ) : ℝ) * C := by
        simp [hcard]
  have hnm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hnmnon : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hslack : 0 ≤ ((n - 1 : ℕ) : ℝ) *
      (δ / 2 - ε * pricePrefixBound n m M) :=
    mul_nonneg hnmnon (sub_nonneg.mpr hprefix)
  have hcoarse : (4 + ((n - 1 : ℕ) : ℝ) / 2) * δ ≤
      ((n : ℝ) + 3) * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ
    rw [hnm]
    linarith
  have hpenalty : (4 + ((n - 1 : ℕ) : ℝ) / 2) * δ ≤
      γ / (8 * (n : ℝ)) := hcoarse.trans hδbudget
  have hidentity :
      γ * (1 / (n : ℝ) - ρ) -
          ρ * (2 * (((m / n : ℕ) : ℝ) + 2) * V) -
        (((n - 1 : ℕ) : ℝ) *
          (ε * pricePrefixBound n m M +
            ρ * (2 * (((m / n : ℕ) : ℝ) + 1) * V)) + 4 * δ) =
      γ / (n : ℝ) -
        ρ * (γ + 2 * (((m / n : ℕ) : ℝ) + 2) * V +
          ((n - 1 : ℕ) : ℝ) * (2 * (((m / n : ℕ) : ℝ) + 1) * V)) -
        (4 + ((n - 1 : ℕ) : ℝ) / 2) * δ +
        ((n - 1 : ℕ) : ℝ) * (δ / 2 - ε * pricePrefixBound n m M) := by
    ring
  have hfractions : γ / (n : ℝ) - γ / (4 * (n : ℝ)) -
      γ / (8 * (n : ℝ)) = 5 * γ / (8 * (n : ℝ)) := by
    field_simp [ne_of_gt hnR]
    ring
  have hnumeric : 5 * γ / (8 * (n : ℝ)) ≤
      γ * (1 / (n : ℝ) - ρ) -
          ρ * (2 * (((m / n : ℕ) : ℝ) + 2) * V) -
        (((n - 1 : ℕ) : ℝ) *
          (ε * pricePrefixBound n m M +
            ρ * (2 * (((m / n : ℕ) : ℝ) + 1) * V)) + 4 * δ) := by
    rw [hidentity]
    linarith
  change 5 * γ / (8 * (n : ℝ)) ≤
    (∑ j : Fin n, F A i j) - (∑ k : Fin n, F A k i)
  dsimp [C] at hinsum
  linarith

end FairDivision.FE

#print axioms FairDivision.FE.outside_shifted_divergence_ge_five_eighths_item
