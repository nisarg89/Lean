import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxProgram
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.BoxedFiniteReducedMarginSearch
import Mathlib.Tactic

/-!
# Positive comparison margin and the exact Lax face query

The split-coordinate Lax program has a positive objective feasible
point exactly when the bounded reduced-Cramer comparison search
succeeds. This is a semantic adapter for replacing a physical Cramer
probe by one published exact rational LP call. It is
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram

/-- Encode any free rational point with nonnegative positive and
negative parts. -/
def comparisonLaxEncodePoint {n : ℕ} {anchor : Fin n}
    (x : ComparisonMarginColumn n anchor → ℚ) :
    ComparisonLaxSplitVar n anchor → ℚ
  | .inl j => max (x j) 0
  | .inr j => max (-x j) 0

theorem comparisonLaxEncodePoint_nonneg
    {n : ℕ} {anchor : Fin n}
    (x : ComparisonMarginColumn n anchor → ℚ)
    (t : ComparisonLaxSplitVar n anchor) :
    0 ≤ comparisonLaxEncodePoint x t := by
  cases t with
  | inl j =>
      exact le_max_right (x j) 0
  | inr j =>
      exact le_max_right (-x j) 0

theorem comparisonLaxSplitPoint_encode
    {n : ℕ} {anchor : Fin n}
    (x : ComparisonMarginColumn n anchor → ℚ)
    (j : ComparisonMarginColumn n anchor) :
    comparisonLaxSplitPoint
      (comparisonLaxEncodePoint x) j = x j := by
  by_cases h : 0 ≤ x j
  · have hpos : max (x j) 0 = x j := max_eq_left h
    have hneg : max (-x j) 0 = 0 :=
      max_eq_right (by linarith)
    simp [comparisonLaxSplitPoint,
      comparisonLaxEncodePoint, hpos, hneg]
  · have hnonpos : x j ≤ 0 := le_of_not_ge h
    have hpos : max (x j) 0 = 0 := max_eq_right hnonpos
    have hneg : max (-x j) 0 = -x j :=
      max_eq_left (by linarith)
    simp [comparisonLaxSplitPoint,
      comparisonLaxEncodePoint, hpos, hneg]

/-- A successful reduced-Cramer face probe supplies a positive
feasible point of the exact encoded Lax program. -/
theorem comparisonPrefixLax_positive_of_reduced_some
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (x : ComparisonMarginColumn n anchor → ℚ)
    (hx : comparisonPrefixReducedMarginSearch
      w anchor R k s = some x) :
    ∃ z : ComparisonLaxSplitVar n anchor → ℚ,
      PrimalFeasible (comparisonPrefixLaxProgram
        w anchor R k s)
        (LaxFiniteLP.toFin
          (comparisonLaxVarCode n anchor) z) ∧
      0 < primalValue (comparisonPrefixLaxProgram
        w anchor R k s)
        (LaxFiniteLP.toFin
          (comparisonLaxVarCode n anchor) z) := by
  letI : LinearOrder (ComparisonMarginRow n m) :=
    finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n anchor) :=
    finiteEncodingLinearOrder _
  have hx' : boxedFiniteReducedPositiveMarginSearch
      (comparisonPartialMarginMatrix w anchor
        (comparisonPrefixPartialSign k s))
      comparisonMarginRhs
      (comparisonMarginLower anchor R)
      (comparisonMarginUpper anchor R)
      (.inr ()) = some x := hx
  obtain ⟨hrows, hbox, hmargin⟩ :=
    boxedFiniteReducedPositiveMarginSearch_sound
      (comparisonPartialMarginMatrix w anchor
        (comparisonPrefixPartialSign k s))
      comparisonMarginRhs
      (comparisonMarginLower anchor R)
      (comparisonMarginUpper anchor R)
      (.inr ()) (by rfl) x hx'
  let z := comparisonLaxEncodePoint x
  refine ⟨z, ?_, ?_⟩
  · apply (comparisonPrefixLax_feasible_iff
      w anchor R k s z).mpr
    refine ⟨comparisonLaxEncodePoint_nonneg x, ?_, ?_⟩
    · intro row
      simpa only [z, comparisonLaxSplitPoint_encode]
        using hrows row
    · intro j
      simpa only [z, comparisonLaxSplitPoint_encode]
        using hbox j
  · rw [comparisonPrefixLax_primalValue_eq_margin,
      comparisonLaxSplitPoint_encode]
    exact hmargin

/-- Any positive feasible objective in the exact Lax program yields
success of the original bounded reduced-Cramer face predicate. -/
theorem comparisonPrefixReduced_some_of_lax_positive
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (z : ComparisonLaxSplitVar n anchor → ℚ)
    (hfeasible : PrimalFeasible
      (comparisonPrefixLaxProgram w anchor R k s)
      (LaxFiniteLP.toFin
        (comparisonLaxVarCode n anchor) z))
    (hpositive : 0 < primalValue
      (comparisonPrefixLaxProgram w anchor R k s)
      (LaxFiniteLP.toFin
        (comparisonLaxVarCode n anchor) z)) :
    ∃ x : ComparisonMarginColumn n anchor → ℚ,
      comparisonPrefixReducedMarginSearch
        w anchor R k s = some x := by
  letI : LinearOrder (ComparisonMarginRow n m) :=
    finiteEncodingLinearOrder _
  letI : LinearOrder (ComparisonMarginColumn n anchor) :=
    finiteEncodingLinearOrder _
  obtain ⟨_, hrows, hbox⟩ :=
    (comparisonPrefixLax_feasible_iff
      w anchor R k s z).mp hfeasible
  have hmargin : 0 < comparisonLaxSplitPoint
      z (.inr ()) := by
    simpa only [comparisonPrefixLax_primalValue_eq_margin]
      using hpositive
  obtain ⟨x, hx, _, _, _⟩ :=
    boxedFiniteReducedPositiveMarginSearch_complete
      (comparisonPartialMarginMatrix w anchor
        (comparisonPrefixPartialSign k s))
      comparisonMarginRhs
      (comparisonMarginLower anchor R)
      (comparisonMarginUpper anchor R)
      (.inr ()) (by rfl)
      (comparisonLaxSplitPoint z)
      hrows hbox hmargin
  exact ⟨x, hx⟩

end FairDivision.FE
