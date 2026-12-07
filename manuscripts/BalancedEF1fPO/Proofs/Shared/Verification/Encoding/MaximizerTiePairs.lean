import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.SupportedAssignments
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.GenericComparisonRowObstruction

/-!
# Counting maximizing agent–item pairs

The manuscript's extra-choice count is the number of tied agent–item
pairs minus one chosen base pair per item. This module packages the finite
union of per-item maximizing sets and its cardinality.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The agent–item pairs obtained from a family of recipient sets. -/
def maximizerTiePairs {n m : ℕ}
    (T : Fin m → Finset (Fin n)) : Finset (Fin n × Fin m) := by
  classical
  exact Finset.univ.biUnion fun g => (T g).image fun i => (i, g)

theorem mem_maximizerTiePairs_iff {n m : ℕ}
    (T : Fin m → Finset (Fin n)) (ig : Fin n × Fin m) :
    ig ∈ maximizerTiePairs T ↔ ig.1 ∈ T ig.2 := by
  classical
  constructor
  · intro h
    obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i, hi, hpair⟩ := Finset.mem_image.mp hg
    have heq : (i, g) = ig := hpair
    cases ig with
    | mk j k =>
      cases heq
      exact hi
  · intro h
    apply Finset.mem_biUnion.mpr
    refine ⟨ig.2, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨ig.1, h, rfl⟩

/-- The total number of tied pairs is the sum of per-item tie counts. -/
theorem card_maximizerTiePairs {n m : ℕ}
    (T : Fin m → Finset (Fin n)) :
    (maximizerTiePairs T).card = ∑ g : Fin m, (T g).card := by
  classical
  have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun g => (T g).image fun i => (i, g)) := by
    intro g _ h _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, hix⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hjx⟩ := Finset.mem_image.mp hy
    have hgh : g = h := by
      have hx' : (i, g) = (j, h) := hix.trans hjx.symm
      exact congrArg Prod.snd hx'
    exact hne hgh
  rw [maximizerTiePairs, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.card_image_iff.mpr
  intro i _ j _ hij
  exact congrArg Prod.fst hij

/-- Each item has a tied base agent whenever every recipient set is
nonempty. -/
theorem maximizerTiePairs_covers_items {n m : ℕ}
    (T : Fin m → Finset (Fin n))
    (hne : ∀ g, (T g).Nonempty) :
    ∀ g, ∃ i, (i, g) ∈ maximizerTiePairs T := by
  intro g
  obtain ⟨i, hi⟩ := hne g
  exact ⟨i, (mem_maximizerTiePairs_iff T (i, g)).2 hi⟩

/-- The generic tied-pair cardinality bound is exactly the manuscript's
bound on the total number of additional maximizing recipients. -/
theorem extra_choices_le_of_tie_pair_card_le
    {n m : ℕ} (T : Fin m → Finset (Fin n))
    (hne : ∀ g, (T g).Nonempty)
    (hcard : (maximizerTiePairs T).card ≤ m + 2 * (n - 1)) :
    (∑ g : Fin m, ((T g).card - 1)) ≤ 2 * n - 2 := by
  have hpositive : ∀ g ∈ (Finset.univ : Finset (Fin m)),
      1 ≤ (T g).card := by
    intro g _
    exact Finset.card_pos.mpr (hne g)
  have hsub : (∑ g : Fin m, ((T g).card - 1)) =
      (∑ g : Fin m, (T g).card) - m := by
    simpa using
      (Finset.sum_tsub_distrib (Finset.univ : Finset (Fin m))
        (f := fun g => (T g).card) (g := fun _ => 1) hpositive)
  rw [card_maximizerTiePairs] at hcard
  omega

end FairDivision.FE
