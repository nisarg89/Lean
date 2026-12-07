import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentExactHardness
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.NormalizedMatchingAmplification

/-!
# Actual fairness children of the current exact-hardness parent

The old copied estimates use different shifted predicates. Here the shared
EF[1,1] and swap definitions are used directly with the current intervals.
All finite-set sum operations are existing Mathlib APIs. The exchange proof
uses the same two insert/erase identities as the old mathematical owner
HardnessIntegralPublicTotality, without importing its existence theorem.
The normalized amplification proof is reused, not reconstructed.
-/

set_option autoImplicit false

namespace FEBlueprint.CurrentExactHardness

open FairDivision

private theorem goods_envy_le_two {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g ∧ v i g ≤ 1) (A : Allocation n m)
    (hEF : IsEF11 (additiveAsBundleValue v) A) :
    ∀ i j, additiveValue v i (bundle A j) - additiveValue v i (bundle A i) ≤ 2 := by
  intro i j
  obtain ⟨C, G, hC, hG, hFair⟩ := hEF i j
  change additiveValue v i (bundle A j \ G) ≤
    additiveValue v i (bundle A i \ C) at hFair
  have hOwn : additiveValue v i (bundle A i \ C) ≤ additiveValue v i (bundle A i) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun g _ _ => (hv i g).1)
  have hDeleted : additiveValue v i G ≤ 1 := by
    calc
      _ ≤ ∑ _g ∈ G, (1 : ℝ) := Finset.sum_le_sum (fun g _ => (hv i g).2)
      _ = (G.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hG.2
  have hSplit : additiveValue v i (bundle A j \ G) + additiveValue v i G =
      additiveValue v i (bundle A j) := Finset.sum_sdiff (f := fun g => v i g) hG.1
  linarith only [hFair, hOwn, hDeleted, hSplit]

private theorem chores_envy_le_two {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (hv : ∀ i g, -2 ≤ v i g ∧ v i g ≤ -1) (A : Allocation n m)
    (hEF : IsEF11 (additiveAsBundleValue v) A) :
    ∀ i j, additiveValue v i (bundle A j) - additiveValue v i (bundle A i) ≤ 2 := by
  intro i j
  obtain ⟨C, G, hC, hG, hFair⟩ := hEF i j
  change additiveValue v i (bundle A j \ G) ≤
    additiveValue v i (bundle A i \ C) at hFair
  have hOther : additiveValue v i (bundle A j) ≤ additiveValue v i (bundle A j \ G) :=
    Finset.sum_le_sum_of_subset_of_nonpos Finset.sdiff_subset
      (fun g _ _ => (hv i g).2.trans (by norm_num))
  have hCard : (C.card : ℝ) ≤ 1 := by exact_mod_cast hC.2
  have hDeleted : -2 ≤ additiveValue v i C := by
    have hLower : (C.card : ℝ) * (-2 : ℝ) ≤ additiveValue v i C := by
      calc
        _ = ∑ _g ∈ C, (-2 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun g _ => (hv i g).1)
    nlinarith only [hLower, hCard]
  have hSplit : additiveValue v i (bundle A i \ C) + additiveValue v i C =
      additiveValue v i (bundle A i) := Finset.sum_sdiff (f := fun g => v i g) hC.1
  linarith only [hFair, hOther, hDeleted, hSplit]

/-- The exchange estimate depends on interval width one; it works for both
current sign cases and compares both changed bundles, as shared IsSwapEF does. -/
private theorem swap_envy_le_two {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (hGap : ∀ i g h, v i g - v i h ≤ 1) (A : Allocation n m)
    (hSwap : IsSwapEF v A) :
    ∀ i j, additiveValue v i (bundle A j) - additiveValue v i (bundle A i) ≤ 2 := by
  classical
  intro i j
  by_cases hij : i = j
  · subst j
    simp
  rcases hSwap i j with hNo | ⟨h, hh, g, hg, hFair⟩
  · linarith only [hNo]
  · have hhOwner : A h = i := by simpa only [bundle, Finset.mem_filter,
        Finset.mem_univ, true_and] using hh
    have hgOwner : A g = j := by simpa only [bundle, Finset.mem_filter,
        Finset.mem_univ, true_and] using hg
    have hgNot : g ∉ bundle A i := by simp [bundle, hgOwner, Ne.symm hij]
    have hhNot : h ∉ bundle A j := by simp [bundle, hhOwner, hij]
    have hOwn : additiveValue v i (insert g ((bundle A i).erase h)) =
        additiveValue v i (bundle A i) - v i h + v i g := by
      unfold additiveValue
      rw [Finset.sum_insert (by simp [hgNot]), Finset.sum_erase_eq_sub hh]
      ring
    have hOther : additiveValue v i (insert h ((bundle A j).erase g)) =
        additiveValue v i (bundle A j) - v i g + v i h := by
      unfold additiveValue
      rw [Finset.sum_insert (by simp [hhNot]), Finset.sum_erase_eq_sub hg]
      ring
    rw [hOwn, hOther] at hFair
    have hgap := hGap i g h
    linarith only [hFair, hgap]

/-- The full mathematical fairness service. It introduces no hypothesis
beyond the already stated interval promises and matching feasibility. -/
theorem fairness_children : FairnessChildren := by
  constructor
  · intro sign mode I A hI hFair
    cases mode with
    | deletion =>
        cases sign with
        | goods =>
            apply goods_envy_le_two (realValues I) _ A hFair
            intro i g
            exact_mod_cast hI.2 i g
        | chores =>
            apply chores_envy_le_two (realValues I) _ A hFair
            intro i g
            exact_mod_cast hI.2 i g
    | swap =>
        apply swap_envy_le_two (realValues I) _ A hFair
        intro i g h
        cases sign with
        | goods =>
            have hg := hI.2 i g
            have hh := hI.2 i h
            change (I.values i g : ℝ) - (I.values i h : ℝ) ≤ 1
            exact_mod_cast (show I.values i g - I.values i h ≤ 1 by linarith)
        | chores =>
            have hg := hI.2 i g
            have hh := hI.2 i h
            change (I.values i g : ℝ) - (I.values i h : ℝ) ≤ 1
            exact_mod_cast (show I.values i g - I.values i h ≤ 1 by linarith)
  · intro n Q hn hQ δ hδ hδone hlarge u x hu hx hAdd
    refine NormalizedMatchingAmplification.multiplicativeEF_of_additive
      hn hQ δ hδ hδone hlarge (fun i g => (u i g : ℝ)) x ?_ ?_ hx hAdd
    · intro i g
      exact_mod_cast (hu.1 i g).1
    · intro i
      rcases hu.2 i with hz | ⟨g, hg⟩
      · left
        intro g
        exact_mod_cast hz g
      · exact Or.inr ⟨g, by exact_mod_cast hg⟩

end FEBlueprint.CurrentExactHardness

#print axioms FEBlueprint.CurrentExactHardness.fairness_children
