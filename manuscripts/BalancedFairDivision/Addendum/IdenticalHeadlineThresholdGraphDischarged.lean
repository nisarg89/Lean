import BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphCompact
import BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraph

/-! Discharge of the two hypotheses of `thresholdGraph_isCompact_of_overlap` for the threshold
graph of `thm:items-identical` (TeX proof, "The graph of T is compact"). The faces are indexed by
the admissible matroids (rank `q` on the whole ground set, all bases two-interval), and the face
of `M` is `X₀ ∩ P(M)`. Hypothesis (a) holds because the face is contained in `X₀`, and it is
compact as the intersection of the compact `X₀` with the compact polytope `P(M)`. Hypothesis (b)
holds because `M` has a basis. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphDischarged

open BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphCompact
open BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphFaces
open BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraph
open BalancedFairDivision.Addendum.IdenticalItemsSmallRank
open Matroid

/-- Admissible matroids: rank `q` on the whole ground set with all bases two-interval. -/
abbrev Admissible {Item : Type*} (twoIntervals : Set Item → Prop) (q : ℕ) :=
  {M : Matroid Item // M.E = Set.univ ∧ M.eRank = (q : ℕ∞) ∧
    ∀ base, M.IsBase base → twoIntervals base}

/-- The threshold graph over a compact overlap domain `X₀`, as the union over admissible
matroids `M` of `(X₀ ∩ P(M)) × ⋂_B J(B)`, is compact. No hypothesis on the faces remains. -/
theorem thresholdGraph_isCompact_discharged {Item : Type*} [Fintype Item]
    (value : Set Item → ℝ) (twoIntervals : Set Item → Prop) (q : ℕ)
    (overlap : Set (Item → ℝ)) (overlap_compact : IsCompact overlap) :
    IsCompact (⋃ i : Admissible twoIntervals q,
      {p : (Item → ℝ) × ℝ | p.1 ∈ overlap ∩ basisPolytope i.1 ∧
        ∀ base ∈ {base : Set Item | i.1.IsBase base}, p.2 ∈ Set.Icc
          (sInf (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))
          (sSup (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))}) := by
  have hfinite : Finite (Admissible twoIntervals q) := by
    refine Finite.of_injective
      (fun i : Admissible twoIntervals q => (i.1.E, {base : Set Item | i.1.IsBase base})) ?_
    rintro ⟨m₁, _⟩ ⟨m₂, _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hE, hB⟩ := h
    refine Subtype.ext (Matroid.ext_isBase hE fun B _ => ?_)
    simpa using Set.ext_iff.mp hB B
  have hface : ∀ i : Admissible twoIntervals q, IsCompact (overlap ∩ basisPolytope i.1) :=
    fun i => overlap_compact.inter_right (basisPolytope_isCompact i.1).isClosed
  have hne : ∀ i : Admissible twoIntervals q, ({base : Set Item | i.1.IsBase base}).Nonempty :=
    fun i => by
      obtain ⟨B, hB⟩ := i.1.exists_isBase
      exact ⟨B, hB⟩
  have := hfinite
  have key := thresholdGraph_isCompact_of_overlap (Index := Admissible twoIntervals q)
    value twoIntervals overlap overlap_compact
    (fun i => overlap ∩ basisPolytope i.1) hface (fun i => Set.inter_subset_left)
    (fun i => {base : Set Item | i.1.IsBase base}) hne
  exact key


end BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphDischarged
