import BalancedFairDivision.Addendum.IdenticalHeadlineOverlapClosed
import BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphDischarged

/-! Compactness of the threshold graph over the identical-data overlap domain `X₀ = overlapDomain`.
`overlapDomain` is the continuous image of the compact parameter set `pieceParams`, so it is
compact and in particular closed (`overlapDomain_isClosed`). The threshold graph over it is then
the instance of `thresholdGraph_isCompact_discharged` with overlap domain `overlapDomain m n`. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalHeadlineOverlapThresholdCompact

open BalancedFairDivision.Addendum.IdenticalHeadlineOverlapClosed
open BalancedFairDivision.Addendum.IdenticalHeadlineOverlapDomain
open BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphDischarged
open BalancedFairDivision.Addendum.IdenticalItemsSmallRank

/-- The identical-data overlap domain is compact. -/
theorem overlapDomain_isCompact (m n : ℕ) : IsCompact (overlapDomain m n) := by
  have himage : overlapDomain m n =
      (fun p : ℝ × ℝ × ℝ × ℝ => pieceOverlap m n p.1 p.2.1 p.2.2.1 p.2.2.2) ''
        pieceParams m n := by
    ext x
    constructor
    · rintro ⟨l₁, r₁, l₂, r₂, hp, rfl⟩
      exact ⟨(l₁, r₁, l₂, r₂), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, hp, rfl⟩
  rw [himage]
  exact (pieceParams_isCompact m n).image (pieceOverlap_continuous m n)

/-- The threshold graph over the identical-data overlap domain `X₀` is compact. -/
theorem thresholdGraph_overlapDomain_isCompact (m n : ℕ)
    (value : Set (Option (Fin m)) → ℝ) (twoIntervals : Set (Option (Fin m)) → Prop) (q : ℕ) :
    IsCompact (⋃ i : Admissible twoIntervals q,
      {p : (Option (Fin m) → ℝ) × ℝ | p.1 ∈ overlapDomain m n ∩ basisPolytope i.1 ∧
        ∀ base ∈ {base : Set (Option (Fin m)) | i.1.IsBase base}, p.2 ∈ Set.Icc
          (sInf (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))
          (sSup (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))}) :=
  thresholdGraph_isCompact_discharged value twoIntervals q (overlapDomain m n)
    (overlapDomain_isCompact m n)


end BalancedFairDivision.Addendum.IdenticalHeadlineOverlapThresholdCompact
