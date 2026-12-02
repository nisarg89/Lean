import BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphFaces
import Mathlib.Topology.Order.Compact

/-! Compactness of the threshold graph (TeX proof, "The graph of T is compact"). The graph is the
finite union over the faces of the face graphs. `faceUnion_isClosed` makes it closed. Each face
lies in the compact overlap domain, and every threshold is bounded by the endpoint values of a
chosen candidate base. Since the index is finite, one bound `C` serves all faces. The graph then
lies in the compact set `overlap ×ˢ Icc (-C) C` and is closed, hence compact. The hypothesis
`nonempty` (each face has a candidate base) is what makes the thresholds bounded. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphCompact

open BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphFaces

/-- The finite union of face threshold graphs is compact when the faces lie in a compact
overlap domain and each face has a candidate base. -/
theorem thresholdGraph_isCompact_of_overlap {Item : Type*} [Fintype Item] {Index : Type*}
    [Finite Index] (value : Set Item → ℝ) (twoIntervals : Set Item → Prop)
    (overlap : Set (Item → ℝ)) (overlap_compact : IsCompact overlap)
    (face : Index → Set (Item → ℝ)) (faceCompact : ∀ i, IsCompact (face i))
    (faceSubset : ∀ i, face i ⊆ overlap)
    (candidates : Index → Set (Set Item)) (nonempty : ∀ i, (candidates i).Nonempty) :
    IsCompact (⋃ i, {p : (Item → ℝ) × ℝ | p.1 ∈ face i ∧
      ∀ base ∈ candidates i, p.2 ∈ Set.Icc
        (sInf (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))
        (sSup (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))}) := by
  have hclosed := faceUnion_isClosed value twoIntervals face faceCompact candidates
  have hbound : ∀ i, ∃ M : ℝ, ∀ p ∈ {p : (Item → ℝ) × ℝ | p.1 ∈ face i ∧
      ∀ base ∈ candidates i, p.2 ∈ Set.Icc
        (sInf (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))
        (sSup (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))},
        |p.2| ≤ M := by
    intro i
    obtain ⟨base, hbase⟩ := nonempty i
    refine ⟨|sInf (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted})| +
      |sSup (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted})|, ?_⟩
    rintro p ⟨_, hp⟩
    obtain ⟨h1, h2⟩ := hp base hbase
    exact abs_le.mpr ⟨by linarith [neg_abs_le (sInf (value '' {deleted | ∃ e ∈ base,
        deleted = base \ {e} ∧ twoIntervals deleted})), abs_nonneg (sSup (value '' {deleted |
        ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))],
      by linarith [le_abs_self (sSup (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧
        twoIntervals deleted})), abs_nonneg (sInf (value '' {deleted | ∃ e ∈ base,
        deleted = base \ {e} ∧ twoIntervals deleted}))]⟩
  choose M hM using hbound
  obtain ⟨C, hC⟩ := (Set.finite_range M).bddAbove
  have hsub : (⋃ i, {p : (Item → ℝ) × ℝ | p.1 ∈ face i ∧
      ∀ base ∈ candidates i, p.2 ∈ Set.Icc
        (sInf (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))
        (sSup (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))}) ⊆
      overlap ×ˢ Set.Icc (-C) C := by
    intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    have hle : |p.2| ≤ M i := hM i p hi
    have hC' : M i ≤ C := hC (Set.mem_range_self i)
    exact ⟨faceSubset i hi.1, abs_le.mp (le_trans hle hC')⟩
  exact IsCompact.of_isClosed_subset (overlap_compact.prod isCompact_Icc) hclosed hsub


end BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphCompact
