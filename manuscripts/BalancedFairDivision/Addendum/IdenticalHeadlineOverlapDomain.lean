import BalancedFairDivision.Addendum.IdenticalHeadlineOverlapEndpoints

/-! The identical-data overlap domain `X₀` of `thm:items-identical` (TeX proof, "Write `E₀` for
the coordinate set and `X₀` for the resulting compact set of vectors for pieces of length `m/n`
with at most two intervals"). Items are the unit cells `[g, g+1]`, `g : Fin m`. Let
`q = ⌈m/n⌉` and `d = nq − m`. A piece is two ordered intervals `[l₁, r₁] ∪ [l₂, r₂] ⊆ [0, m]`
of total length `m/n`. Its overlap vector has one real coordinate per item (`some g`, the
overlap of the piece with cell `g`) and a dummy coordinate (`none`) of value `d/n`. When `d = 0`
the dummy value is `0`, so the dummy coordinate is a constant zero coordinate, which does not
change the set up to a coordinate projection. The sum-`q` property is not proved here. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalHeadlineOverlapDomain

open FairDivision.BF.Addendum.IdenticalHeadlineOverlapEndpoints

/-- The rounded quotient `q = ⌈m/n⌉`. -/
def ceilQuot (m n : ℕ) : ℕ := (m + n - 1) / n

/-- The dummy coordinate value `d/n` with `d = nq − m`. -/
noncomputable def dummyValue (m n : ℕ) : ℝ := ((n * ceilQuot m n - m : ℕ) : ℝ) / n

/-- Two ordered intervals `[l₁, r₁] ∪ [l₂, r₂]` inside `[0, m]` with total length `m/n`. -/
def IsTwoIntervalPiece (m n : ℕ) (l₁ r₁ l₂ r₂ : ℝ) : Prop :=
  0 ≤ l₁ ∧ l₁ ≤ r₁ ∧ r₁ ≤ l₂ ∧ l₂ ≤ r₂ ∧ r₂ ≤ (m : ℝ) ∧
    (r₁ - l₁) + (r₂ - l₂) = (m : ℝ) / n

/-- Overlap vector of the piece: real coordinate `g` is the overlap with cell `g`, and the
coordinate `none` is the dummy of value `d/n`. -/
noncomputable def pieceOverlap (m n : ℕ) (l₁ r₁ l₂ r₂ : ℝ) : Option (Fin m) → ℝ
  | none => dummyValue m n
  | some g => twoIntervalOverlap l₁ r₁ l₂ r₂ g

/-- The identical-data overlap domain `X₀`: overlap vectors of two-interval pieces of length
`m/n`, together with their dummy coordinate. -/
noncomputable def overlapDomain (m n : ℕ) : Set (Option (Fin m) → ℝ) :=
  {x | ∃ l₁ r₁ l₂ r₂ : ℝ, IsTwoIntervalPiece m n l₁ r₁ l₂ r₂ ∧
    x = pieceOverlap m n l₁ r₁ l₂ r₂}

end BalancedFairDivision.Addendum.IdenticalHeadlineOverlapDomain
