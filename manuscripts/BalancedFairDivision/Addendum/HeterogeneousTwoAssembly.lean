import BalancedFairDivision.Addendum.HeterogeneousTwoExistence
import BalancedFairDivision.Addendum.HeterogeneousTwoSupport
import BalancedFairDivision.Addendum.HeterogeneousTwoRounding
import BalancedFairDivision.Addendum.AdmissibleRoundingFlow

/-! Endpoint allocation assembly for the heterogeneous two-interval argument. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.HeterogeneousTwoAssembly

open scoped BigOperators
open FairDivision
open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open FairDivision.BF.Addendum.HeterogeneousTwoExistence
open FairDivision.BF.Addendum.HeterogeneousTwoSupport

/-- Every admissible allocation has threshold-admissible bundles in its overlap rows. -/
theorem admissible_bundle_threshold {n m : ℕ} {weight : Weights n}
    {allocation : Allocation n m} (label : Fin n)
    (hadmissible : IsAdmissibleRounding (roundingEpsilon n m)
      (fun agent item => overlap (m := m) weight agent item) allocation) :
    ThresholdAdmissible (overlap (m := m) weight label) (roundingEpsilon n m)
      (m / n) (upperSize n m) (bundle allocation label) := by
  let row : Fin m → ℝ := overlap (m := m) weight label
  let ε := roundingEpsilon n m
  let s := m / n
  let q := upperSize n m
  let items := bundle allocation label
  have hcard : items.card = s ∨ items.card = q := by
    simpa [items, s, q, upperSize] using hadmissible.1 label
  have hmandatory : mandatory row ε ⊆ items := by
    intro item hitem
    have hlarge : 1 - ε < overlap weight label item := by
      simpa [row, ε] using (Finset.mem_filter.mp hitem).2
    rcases hadmissible with ⟨_, hmandatory, _⟩
    simpa [items, bundle] using hmandatory label item hlarge
  have hallowed : items ⊆ allowed row ε := by
    intro item hitem
    have howner : allocation item = label := by
      simpa [items, bundle] using hitem
    have hsmall : ε ≤ overlap weight label item := by
      rcases hadmissible with ⟨_, _, hallowed⟩
      simpa [howner] using hallowed item
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [row] using hsmall⟩
  exact ⟨hcard, hmandatory, hallowed⟩

private theorem admissible_endpoint_isIntervalConnected {n m : ℕ} {weight : Weights n}
    (hsource : weight ∈ source n) (allocation : Allocation n m)
    (hadmissible : IsAdmissibleRounding (roundingEpsilon n m)
      (fun label item => overlap (m := m) weight label item) allocation) :
    IsIntervalConnected 2 allocation := by
  intro label
  let ε := roundingEpsilon n m
  have hε : 0 < ε := by
    dsimp [ε, roundingEpsilon]
    positivity
  obtain ⟨piece, hrow⟩ := exists_orderedPiece_for_overlap (m := m)
    (weight := weight) hsource label
  have hadm := admissible_bundle_threshold label hadmissible
  rw [← hrow] at hadm
  exact thresholdAdmissible_two_intervals hε hadm

theorem overlap_isBalancedFractional {n m : ℕ} (hn : 0 < n) {weight : Weights n}
    (hslice : weight ∈ slice n) :
    IsBalancedFractional (fun label item => overlap (m := m) weight label item) := by
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hDivision : (n : ℝ) * ((m / n : ℕ) : ℝ) + ((m % n : ℕ) : ℝ) = m := by
    exact_mod_cast (Nat.div_add_mod m n)
  have hRemainder : ((m % n : ℕ) : ℝ) < n := by
    exact_mod_cast (Nat.mod_lt m hn)
  have hFloor : ((m / n : ℕ) : ℝ) ≤ (m : ℝ) / n := by
    apply (le_div_iff₀ hnReal).2
    nlinarith
  have hCeiling : (m : ℝ) / n ≤ ((m / n : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hnReal).2
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro label item
    exact overlap_nonneg weight label item
  · intro item
    exact sum_overlap_column (weight := weight) hslice.1 item
  · intro label
    have hrow : (∑ item : Fin m, overlap weight label item) = (m : ℝ) / n := by
      rw [sum_overlap_row, hslice.2 label, div_eq_mul_inv]
    rw [hrow]
    exact ⟨hFloor, hCeiling⟩

theorem exists_items_two_endpoint_allocation {n m : ℕ} (hn : 0 < n)
    {weight : Weights n} (hslice : weight ∈ slice n) :
    ∃ allocation : Allocation n m,
      IsAdmissibleRounding (roundingEpsilon n m)
        (fun label item => overlap (m := m) weight label item) allocation ∧
      IsIntervalConnected 2 allocation := by
  obtain ⟨allocation, hadmissible, _⟩ :=
    exists_admissible_rounding hn (overlap_isBalancedFractional hn hslice)
  exact ⟨allocation, hadmissible,
    admissible_endpoint_isIntervalConnected hslice.1 allocation hadmissible⟩

noncomputable def itemsTwoScoreThreshold {n m : ℕ} (weight : Weights n)
    (hslice : weight ∈ slice n) (hm : n ≤ m)
    (valuation : Fin n → Finset (Fin m) → ℝ) : Fin n → Fin n → ℝ :=
  fun observer position =>
    Classical.choose (exists_balanced_overlap_score hslice position hm (valuation observer))

theorem exists_items_two_endpoint_score_bracket {n m : ℕ} {weight : Weights n}
    (hslice : weight ∈ slice n) (hm : n ≤ m) (allocation : Allocation n m)
    (hadmissible : IsAdmissibleRounding (roundingEpsilon n m)
      (fun label item => overlap (m := m) weight label item) allocation)
    (observer position : Fin n) (valuation : Fin n → Finset (Fin m) → ℝ) :
    ∃ lower upper,
      CanDelete 2 lower (bundle allocation position) ∧
      CanDelete 2 upper (bundle allocation position) ∧
      HasAtMostIntervals 2 (bundle allocation position \ lower) ∧
      HasAtMostIntervals 2 (bundle allocation position \ upper) ∧
      valuation observer (bundle allocation position \ lower) ≤
        itemsTwoScoreThreshold weight hslice hm valuation observer position ∧
      itemsTwoScoreThreshold weight hslice hm valuation observer position ≤
        valuation observer (bundle allocation position \ upper) := by
  let items := bundle allocation position
  have hthresholdItems := admissible_bundle_threshold position hadmissible
  have hthreshold := Classical.choose_spec
    (exists_balanced_overlap_score hslice position hm (valuation observer))
  obtain ⟨lowerResidual, upperResidual, hlower, hupper, hlow, hup⟩ :=
    hthreshold items hthresholdItems
  let lower := (items \ lowerResidual)
  let upper := (items \ upperResidual)
  have hlowerResidual : items \ lower = lowerResidual := by
    ext item
    constructor
    · intro hmem
      have hi : item ∈ items := (Finset.mem_sdiff.mp hmem).1
      have hnot : item ∉ lower := (Finset.mem_sdiff.mp hmem).2
      by_contra hres
      exact hnot (Finset.mem_sdiff.mpr ⟨hi, hres⟩)
    · intro hres
      exact Finset.mem_sdiff.mpr ⟨hlower.1 hres, fun hdel => (Finset.mem_sdiff.mp hdel).2 hres⟩
  have hupperResidual : items \ upper = upperResidual := by
    ext item
    constructor
    · intro hmem
      have hi : item ∈ items := (Finset.mem_sdiff.mp hmem).1
      have hnot : item ∉ upper := (Finset.mem_sdiff.mp hmem).2
      by_contra hres
      exact hnot (Finset.mem_sdiff.mpr ⟨hi, hres⟩)
    · intro hres
      exact Finset.mem_sdiff.mpr ⟨hupper.1 hres, fun hdel => (Finset.mem_sdiff.mp hdel).2 hres⟩
  have hLowerDelete : CanDelete 2 lower items := by
    refine ⟨Finset.sdiff_subset, ?_⟩
    simpa [lower] using hlower.2.1
  have hUpperDelete : CanDelete 2 upper items := by
    refine ⟨Finset.sdiff_subset, ?_⟩
    simpa [upper] using hupper.2.1
  refine ⟨lower, upper, hLowerDelete, hUpperDelete, ?_, ?_, ?_, ?_⟩
  · rw [hlowerResidual]
    exact hlower.2.2.2
  · rw [hupperResidual]
    exact hupper.2.2.2
  · rw [hlowerResidual]
    simpa [itemsTwoScoreThreshold] using hlow
  · rw [hupperResidual]
    simpa [itemsTwoScoreThreshold] using hup

theorem exists_items_two_endpoint_ef_of_favorite_thresholds {n m : ℕ} (hn : 0 < n)
    {weight : Weights n} (hslice : weight ∈ slice n) (hm : n ≤ m)
    (valuation : Fin n → Finset (Fin m) → ℝ)
    (hfavorite : ∀ observer position,
      itemsTwoScoreThreshold weight hslice hm valuation observer position ≤
        itemsTwoScoreThreshold weight hslice hm valuation observer observer) :
    ∃ allocation : Allocation n m,
      IsBalanced allocation ∧ IsIntervalConnected 2 allocation ∧
        IsEFkkWithWitnesses 2 (HasAtMostIntervals 2) valuation allocation := by
  apply FairDivision.BF.Addendum.exists_efTwo_of_admissible_score_bounds hn
    (overlap_isBalancedFractional hn hslice) valuation
    (itemsTwoScoreThreshold weight hslice hm valuation)
    (HasAtMostIntervals 2) hfavorite
  · intro allocation hadmissible
    exact admissible_endpoint_isIntervalConnected hslice.1 allocation hadmissible
  · intro allocation hadmissible observer position
    obtain ⟨lower, upper, hLowerDelete, hUpperDelete,
      hLowerAllowed, hUpperAllowed, hLowerValue, hUpperValue⟩ :=
      exists_items_two_endpoint_score_bracket hslice hm allocation hadmissible
        observer position valuation
    exact ⟨lower, upper, hLowerDelete, hUpperDelete, hLowerAllowed, hUpperAllowed,
      hLowerValue, hUpperValue⟩


end FairDivision.BF.Addendum.HeterogeneousTwoAssembly
