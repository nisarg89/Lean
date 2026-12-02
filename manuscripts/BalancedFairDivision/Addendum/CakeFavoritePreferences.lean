import FairDivision.Finite.PositiveBirkhoffMatching
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences

/-! The closed-cover reduction of JPZ favorite matching to a paired zero. -/

set_option autoImplicit false

namespace FairDivision.BalancedFairDivision.Addendum.CakeFavoritePreferences

open Filter Set
open scoped BigOperators Topology

variable {X ι : Type*} [MetricSpace X] [Fintype ι]

private noncomputable def cutoff (radius : ℝ) (favorite : Set X) (point : X) : ℝ := by
  classical
  exact if favorite.Nonempty then max 0 (radius - Metric.infDist point favorite) else 0

private theorem continuous_cutoff (radius : ℝ) (favorite : Set X) :
    Continuous (cutoff radius favorite) := by
  classical
  unfold cutoff
  exact Continuous.if_const favorite.Nonempty
    (continuous_const.max (continuous_const.sub (Metric.continuous_infDist_pt favorite)))
    continuous_const

private theorem cutoff_nonneg (radius : ℝ) (favorite : Set X) (point : X) :
    0 ≤ cutoff radius favorite point := by
  classical
  by_cases h : favorite.Nonempty <;> simp [cutoff, h]

private theorem cutoff_pos_iff {radius : ℝ} {favorite : Set X} {point : X} :
    0 < cutoff radius favorite point ↔
      favorite.Nonempty ∧ Metric.infDist point favorite < radius := by
  classical
  by_cases h : favorite.Nonempty <;> simp [cutoff, h, lt_max_iff, sub_pos]

private theorem cutoff_image (radius : ℝ) (favorite : Set X) (point : X)
    {relabel : X → X} (hIsometry : Isometry relabel) :
    cutoff radius (relabel '' favorite) (relabel point) = cutoff radius favorite point := by
  classical
  simp [cutoff, Metric.infDist_image hIsometry]

private noncomputable def weights (radius : ℝ) (favorite : ι → ι → Set X)
    (point : X) (agent position : ι) : ℝ :=
  cutoff radius (favorite agent position) point /
    ∑ label, cutoff radius (favorite agent label) point

private theorem cutoff_sum_pos {radius : ℝ} (hRadius : 0 < radius)
    {favorite : ι → ι → Set X} {point : X} (agent : ι)
    (hCover : ∃ position, point ∈ favorite agent position) :
    0 < ∑ label, cutoff radius (favorite agent label) point := by
  obtain ⟨position, hPosition⟩ := hCover
  apply lt_of_lt_of_le (cutoff_pos_iff.mpr ⟨⟨point, hPosition⟩, ?_⟩)
    (Finset.single_le_sum (fun label _ => cutoff_nonneg radius (favorite agent label) point)
      (Finset.mem_univ position))
  simpa [Metric.infDist_zero_of_mem hPosition] using hRadius

private theorem continuousOn_weights (radius : ℝ) (favorite : ι → ι → Set X)
    (source : Set X) (agent position : ι)
    (hDenom : ∀ point ∈ source, 0 < ∑ label, cutoff radius (favorite agent label) point) :
    ContinuousOn (fun point => weights radius favorite point agent position) source := by
  exact (continuous_cutoff radius (favorite agent position)).continuousOn.div
    (continuous_finsetSum _ fun label _ => continuous_cutoff radius (favorite agent label)).continuousOn
    (fun point hPoint => (hDenom point hPoint).ne')

private theorem weights_row_sum (radius : ℝ) (favorite : ι → ι → Set X)
    (point : X) (agent : ι)
    (hDenom : 0 < ∑ label, cutoff radius (favorite agent label) point) :
    (∑ position, weights radius favorite point agent position) = 1 := by
  simp only [weights, ← Finset.sum_div, div_self hDenom.ne']

private theorem weights_relabel (radius : ℝ) (favorite : ι → ι → Set X)
    (point : X) (agent position : ι) (perm : Equiv.Perm ι)
    {relabel : X → X} (hIsometry : Isometry relabel)
    (hFavorite : ∀ label, relabel '' favorite agent label = favorite agent (perm label)) :
    weights radius favorite (relabel point) agent (perm position) =
      weights radius favorite point agent position := by
  have hCutoff (label : ι) :
      cutoff radius (favorite agent (perm label)) (relabel point) =
        cutoff radius (favorite agent label) point := by
    rw [← hFavorite label, cutoff_image radius _ _ hIsometry]
  unfold weights
  rw [hCutoff, ← Equiv.sum_comp perm (fun label => cutoff radius (favorite agent label) (relabel point))]
  simp only [hCutoff]

/-- The topological input: some point simultaneously zeros the length defect and the
column defects of any continuous, equivariant family of probability rows. -/
def PairedZero {V : Type*} [Zero V] (source : Set X) (lengthDefect : X → V)
    (relabel : Equiv.Perm ι → X → X) : Prop :=
  ∀ weight : X → Matrix ι ι ℝ,
    (∀ agent position, ContinuousOn (fun point => weight point agent position) source) →
    (∀ point ∈ source, ∀ agent position, 0 ≤ weight point agent position) →
    (∀ point ∈ source, ∀ agent, ∑ position, weight point agent position = 1) →
    (∀ perm point, ∀ agent position,
      weight (relabel perm point) agent (perm position) = weight point agent position) →
    ∃ point ∈ source, lengthDefect point = 0 ∧
      ∀ position, (∑ agent, weight point agent position) - 1 = 0

/-- An abstract paired-zero theorem implies a simultaneous length zero and a bijective
assignment of positions from the agents' equivariant closed favorite covers. -/
theorem exists_favorite_matching_of_pairedZero
    {V : Type*} [Zero V] [TopologicalSpace V] [T2Space V]
    {source : Set X} (hCompact : IsCompact source)
    {lengthDefect : X → V} (hLength : Continuous lengthDefect)
    {relabel : Equiv.Perm ι → X → X} (hIsometry : ∀ perm, Isometry (relabel perm))
    (hPair : PairedZero source lengthDefect relabel)
    (favorite : ι → ι → Set X) (hClosed : ∀ agent position, IsClosed (favorite agent position))
    (hCover : ∀ point ∈ source, ∀ agent, ∃ position, point ∈ favorite agent position)
    (hFavorite : ∀ perm agent position,
      relabel perm '' favorite agent position = favorite agent (perm position)) :
    ∃ point ∈ source, lengthDefect point = 0 ∧
      ∃ perm : Equiv.Perm ι, ∀ agent, point ∈ favorite agent (perm agent) := by
  classical
  let zeroSource : Set X := source ∩ {point | lengthDefect point = 0}
  have hZeroCompact : IsCompact zeroSource :=
    hCompact.inter_right (isClosed_eq hLength continuous_const)
  let radius (step : ℕ) : ℝ := 1 / ((step : ℝ) + 1)
  have hApprox (step : ℕ) : ∃ point ∈ zeroSource, ∃ perm : Equiv.Perm ι,
      ∀ agent, (favorite agent (perm agent)).Nonempty ∧
        Metric.infDist point (favorite agent (perm agent)) < radius step := by
    have hRadius : 0 < radius step :=
      div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg step) zero_lt_one)
    let weight : X → Matrix ι ι ℝ := weights (radius step) favorite
    have hDenom (point : X) (hPoint : point ∈ source) (agent : ι) :
        0 < ∑ label, cutoff (radius step) (favorite agent label) point :=
      cutoff_sum_pos hRadius agent (hCover point hPoint agent)
    have hNonneg (point : X) (hPoint : point ∈ source) (agent position : ι) :
        0 ≤ weight point agent position :=
      div_nonneg (cutoff_nonneg _ _ _) (hDenom point hPoint agent).le
    have hRow (point : X) (hPoint : point ∈ source) (agent : ι) :
        ∑ position, weight point agent position = 1 :=
      weights_row_sum _ _ _ _ (hDenom point hPoint agent)
    obtain ⟨point, hPoint, hAtZero, hColumn⟩ := hPair weight
      (fun agent position => continuousOn_weights _ _ _ agent position
        (fun point hPoint => hDenom point hPoint agent)) hNonneg hRow
      (fun perm point agent position => weights_relabel _ _ point agent position perm
        (hIsometry perm) (hFavorite perm agent))
    have hStochastic : weight point ∈ doublyStochastic ℝ ι :=
      mem_doublyStochastic_iff_sum.mpr
        ⟨hNonneg point hPoint, hRow point hPoint, fun position => sub_eq_zero.mp (hColumn position)⟩
    obtain ⟨perm, hPerm⟩ := FairDivision.Finite.exists_positive_matching_of_doublyStochastic
      (weight point) hStochastic
    exact ⟨point, ⟨hPoint, hAtZero⟩, perm, fun agent =>
      cutoff_pos_iff.mp ((div_pos_iff_of_pos_right (hDenom point hPoint agent)).mp (hPerm agent))⟩
  choose point hPoint perm hNear using hApprox
  obtain ⟨fixed, hFiber⟩ := Finite.exists_infinite_fiber perm
  have hFrequently : ∃ᶠ step in atTop, perm step = fixed := by
    rw [frequently_atTop]
    intro bound
    by_contra! hBound
    apply (Set.infinite_coe_iff.mp hFiber)
    refine (Set.finite_Iio bound).subset ?_
    intro step hStep
    exact lt_of_not_ge (fun hLe => hBound step hLe (by simpa using hStep))
  obtain ⟨pick, hPick, hFixed⟩ := extraction_of_frequently_atTop hFrequently
  obtain ⟨limit, hLimit, subseq, hSubseq, hConverges⟩ :=
    hZeroCompact.isSeqCompact (x := point ∘ pick) (fun step => hPoint (pick step))
  have hScale : Tendsto (fun step => radius (pick (subseq step))) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hPick.comp hSubseq).tendsto_atTop
  refine ⟨limit, hLimit.1, hLimit.2, fixed, fun agent => ?_⟩
  have hNearFixed (step : ℕ) : (favorite agent (fixed agent)).Nonempty ∧
      Metric.infDist (point (pick step)) (favorite agent (fixed agent)) < radius (pick step) := by
    simpa only [hFixed step] using hNear (pick step) agent
  apply (hClosed agent (fixed agent)).mem_iff_infDist_zero (hNearFixed 0).1 |>.mpr
  have hDistLimit := ((Metric.continuous_infDist_pt (favorite agent (fixed agent))).tendsto limit).comp
    hConverges
  exact le_antisymm
    (le_of_tendsto_of_tendsto' hDistLimit hScale (fun step => (hNearFixed (subseq step)).2.le))
    Metric.infDist_nonneg


end FairDivision.BalancedFairDivision.Addendum.CakeFavoritePreferences
