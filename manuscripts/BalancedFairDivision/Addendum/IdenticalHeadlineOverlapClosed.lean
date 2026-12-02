import BalancedFairDivision.Addendum.IdenticalHeadlineOverlapDomain
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Order.Lattice

/-! Closedness of the identical-data overlap domain `X₀` in the coordinate topology (TeX: `X_0`
is compact). The piece parameters `(l₁, r₁, l₂, r₂)` range over a compact box cut out by closed
inequalities, and the overlap map is continuous in those parameters. So `overlapDomain` is the
continuous image of a compact set, hence compact and closed. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalHeadlineOverlapClosed

open FairDivision.BF.Addendum.IdenticalHeadlineOverlapEndpoints
open BalancedFairDivision.Addendum.IdenticalHeadlineOverlapDomain

/-- The parameter set of two-interval pieces of length `m/n`. -/
def pieceParams (m n : ℕ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | IsTwoIntervalPiece m n p.1 p.2.1 p.2.2.1 p.2.2.2}

theorem pieceParams_isCompact (m n : ℕ) : IsCompact (pieceParams m n) := by
  have c1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.1 := continuous_fst
  have c2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have c4 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2 := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hclosed : IsClosed (pieceParams m n) := by
    unfold pieceParams IsTwoIntervalPiece
    simp only [Set.ofPred_and]
    exact (isClosed_le continuous_const c1).inter ((isClosed_le c1 c2).inter
      ((isClosed_le c2 c3).inter ((isClosed_le c3 c4).inter
        ((isClosed_le c4 continuous_const).inter
          (isClosed_eq ((c2.sub c1).add (c4.sub c3)) continuous_const)))))
  have hbox : IsCompact (Set.Icc (0 : ℝ) m ×ˢ Set.Icc (0 : ℝ) m ×ˢ Set.Icc (0 : ℝ) m ×ˢ
      Set.Icc (0 : ℝ) m) :=
    (isCompact_Icc).prod ((isCompact_Icc).prod ((isCompact_Icc).prod isCompact_Icc))
  refine IsCompact.of_isClosed_subset hbox hclosed ?_
  rintro ⟨l₁, r₁, l₂, r₂⟩ ⟨h₁, h₁', h₂, h₃, h₄, _⟩
  exact ⟨⟨h₁, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, h₄⟩⟩

theorem pieceOverlap_continuous (m n : ℕ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => pieceOverlap m n p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine continuous_pi fun o => ?_
  cases o with
  | none => exact continuous_const
  | some g =>
    show Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      twoIntervalOverlap p.1 p.2.1 p.2.2.1 p.2.2.2 g
    unfold twoIntervalOverlap cellOverlap clipCell
    fun_prop

/-- The identical-data overlap domain `X₀` is closed in the coordinate topology. -/
theorem overlapDomain_isClosed (m n : ℕ) : IsClosed (overlapDomain m n) := by
  have himage : overlapDomain m n =
      (fun p : ℝ × ℝ × ℝ × ℝ => pieceOverlap m n p.1 p.2.1 p.2.2.1 p.2.2.2) '' pieceParams m n := by
    ext x
    constructor
    · rintro ⟨l₁, r₁, l₂, r₂, hp, rfl⟩
      exact ⟨(l₁, r₁, l₂, r₂), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, hp, rfl⟩
  rw [himage]
  exact ((pieceParams_isCompact m n).image (pieceOverlap_continuous m n)).isClosed


end BalancedFairDivision.Addendum.IdenticalHeadlineOverlapClosed
