import BalancedFairDivision.Addendum.IdenticalHeadlineFaceGraphClosed

/-! Compactness step of `thm:items-identical` (TeX proof, "The graph of T is compact"): the
threshold graph is the finite union, over the faces, of the face graphs. Each face graph is
closed by `faceThresholdGraph_isClosed`, so the finite union is closed. Compactness then
follows from closedness in the compact overlap domain, which is handled separately. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphFaces

open BalancedFairDivision.Addendum.IdenticalHeadlineFaceGraphClosed

/-- The union over a finite index of face threshold graphs is closed, provided each face is
compact and its graph uses the closed candidate intervals of `faceThresholdGraph_isClosed`. -/
theorem faceUnion_isClosed {Item : Type*} [Fintype Item] {Index : Type*} [Finite Index]
    (value : Set Item → ℝ) (twoIntervals : Set Item → Prop)
    (face : Index → Set (Item → ℝ)) (faceCompact : ∀ i, IsCompact (face i))
    (candidates : Index → Set (Set Item)) :
    IsClosed (⋃ i, {p : (Item → ℝ) × ℝ | p.1 ∈ face i ∧
      ∀ base ∈ candidates i, p.2 ∈ Set.Icc
        (sInf (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))
        (sSup (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))}) :=
  isClosed_iUnion_of_finite fun i =>
    faceThresholdGraph_isClosed value twoIntervals (face i) (faceCompact i) (candidates i)


end BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphFaces
