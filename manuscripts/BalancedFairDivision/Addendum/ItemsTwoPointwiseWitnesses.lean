import BalancedFairDivision.Addendum.HeterogeneousTwoAssembly
import BalancedFairDivision.Addendum.RestrictedQueryUpperAssembly

/-! Extract restricted deletion witnesses after the favorite-position assignment. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsTwoPointwiseWitnesses

open FairDivision.Topology.ConstrainedNecklace.Configuration
open HeterogeneousTwoAssembly FairDivision.Cake.NecklaceItemOverlaps HeterogeneousTwoSupport
open FairDivision.Finite.AdmissibleRounding

/-- Favorite score brackets at the selected point yield a two-interval allocation
whose EF[2,2] comparisons use only the fixed query family. -/
theorem restrictedWitnessFeasible_of_favorite_scores {n m : ℕ} (hn : 0 < n)
    (point : slice n) (v : Fin n → Finset (Fin m) → ℝ) (score : Fin n → Fin n → ℝ)
    (assignment : Equiv.Perm (Fin n))
    (hbracket : ∀ observer position A,
      ThresholdAdmissible (overlap point.val position) (roundingEpsilon n m)
        (m / n) (upperSize n m) A →
      ∃ L U, IsDeletionWitness (upperSize n m - 1) (HasAtMostIntervals 2) A L ∧
        IsDeletionWitness (upperSize n m - 1) (HasAtMostIntervals 2) A U ∧
        v observer L ≤ score observer position ∧ score observer position ≤ v observer U)
    (hfavorite : ∀ observer position, score observer position ≤ score observer (assignment observer)) :
    RestrictedWitnessFeasible 2 2 v := by
  obtain ⟨A, hadmissible, hconnected⟩ := exists_items_two_endpoint_allocation hn point.property
  have hceil : m / n ≤ upperSize n m ∧ upperSize n m ≤ m / n + 1 := by
    unfold upperSize
    split <;> omega
  have queried (position : Fin n) {residual : Finset (Fin m)}
      (witness : IsDeletionWitness (upperSize n m - 1) (HasAtMostIntervals 2)
        (bundle A position) residual) :
      residual ∈ nonadaptiveWitnessQueries m (upperSize n m) := by
    obtain ⟨hsubset, hdeletions, hcap, hgeometry⟩ := witness
    have hcard := Finset.card_sdiff_add_card_eq_card hsubset
    have hbalanced := hadmissible.1 position
    exact mem_nonadaptiveWitnessQueries.mpr ⟨hgeometry, by omega⟩
  let relabeled : Allocation n m := assignment.symm ∘ A
  have bundle_relabeled (owner : Fin n) :
      bundle relabeled owner = bundle A (assignment owner) := by
    ext item
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
    exact assignment.symm_apply_eq
  refine ⟨relabeled, ?_, ?_, ?_⟩
  · intro owner
    rw [bundle_relabeled]
    exact hadmissible.1 (assignment owner)
  · intro owner
    rw [bundle_relabeled]
    exact hconnected (assignment owner)
  · intro owner other
    rw [bundle_relabeled owner, bundle_relabeled other]
    have bracket (observer position : Fin n) :=
      hbracket observer position (bundle A position) (admissible_bundle_threshold position hadmissible)
    obtain ⟨_, upper, _, hupper, _, hupperValue⟩ := bracket owner (assignment owner)
    obtain ⟨lower, _, hlower, _, hlowerValue, _⟩ := bracket owner (assignment other)
    refine ⟨bundle A (assignment owner) \ upper, bundle A (assignment other) \ lower,
      ⟨Finset.sdiff_subset, hupper.2.1⟩, ⟨Finset.sdiff_subset, hlower.2.1⟩, ?_, ?_, ?_⟩
    · rw [Finset.sdiff_sdiff_eq_self hupper.1]
      exact queried (assignment owner) hupper
    · rw [Finset.sdiff_sdiff_eq_self hlower.1]
      exact queried (assignment other) hlower
    · rw [Finset.sdiff_sdiff_eq_self hupper.1, Finset.sdiff_sdiff_eq_self hlower.1]
      exact hlowerValue.trans ((hfavorite owner (assignment other)).trans hupperValue)

end FairDivision.BF.Addendum.ItemsTwoPointwiseWitnesses
