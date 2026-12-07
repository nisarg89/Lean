import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalPathCritical
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalPathMoveCost
import FairDivision.Finite.ExactFairness.SupportedTransportationPathProgress
import Mathlib.Tactic

/-!
# A progressing rational supported path step

The decoder computes one exact rational critical transfer. Its real
interpretation obeys the finite termination measure and the same
surplus and distance accounting as the manuscript's row correction.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalPathMove

open FairDivision.Finite

/-- Rational column feasibility casts to real column feasibility. -/
theorem isColumnStochasticRat_cast {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (hK : IsColumnStochasticRat K) :
    IsColumnStochastic (fun i g => (K i g : ℝ)) := by
  constructor
  · intro i g
    change (0 : ℝ) ≤ (K i g : ℝ)
    exact (Rat.cast_nonneg (K := ℝ)).2 (hK.1 i g)
  · intro g
    have hc := congrArg (fun x : ℚ => (x : ℝ)) (hK.2 g)
    simpa only [Rat.cast_sum, Rat.cast_one] using hc

/-- Rational support is the same finite support after casting. -/
theorem supportedOnRat_cast {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (K : Fin n → Fin n → ℚ)
    (hK : SupportedOnRat E K) :
    SupportedOn E (fun i g => (K i g : ℝ)) := by
  intro i g h
  apply hK i g
  change (K i g : ℝ) ≠ 0 at h
  exact (Rat.cast_ne_zero (α := ℝ)).1 h

/-- Rational and real row masses agree under the canonical cast. -/
theorem rowMassRat_cast {n : ℕ}
    (K : Fin n → Fin n → ℚ) (i : Fin n) :
    (rowMassRat K i : ℝ) =
      rowMass (fun a g => (K a g : ℝ)) i := by
  simp [rowMassRat, rowMass, Rat.cast_sum]

/-- The rational critical step has the precise finite progress and
cost contracts required for an iterated correction. -/
theorem criticalPathStepRat_spec {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (K : Fin n → Fin n → ℚ)
    (start sink : Fin n) (tail : List (Fin n))
    (hK : IsColumnStochasticRat K)
    (hSupport : SupportedOnRat E K)
    (hdiag : ∀ j, E j j)
    (hends : (start :: tail).getLast
      (List.cons_ne_nil _ _) = sink)
    (hnodup : (start :: tail).Nodup)
    (hchain : List.IsChain (fun i j => 0 < K i j)
      (start :: tail))
    (hne : tail ≠ [])
    (hsurplus : 1 < rowMassRat K start)
    (hdeficit : rowMassRat K sink < 1) :
    let δ := criticalPathAmountRat K start sink tail
    let Z := moveAlongSimplePathRat K start tail δ
    0 < δ ∧ IsColumnStochasticRat Z ∧ SupportedOnRat E Z ∧
      transportMeasure (fun i g => (Z i g : ℝ)) <
        transportMeasure (fun i g => (K i g : ℝ)) ∧
      (∑ i : Fin n, rowSurplus (fun a g => (Z a g : ℝ)) i) =
        (∑ i : Fin n, rowSurplus (fun a g => (K a g : ℝ)) i) -
          (δ : ℝ) ∧
      (∑ a : Fin n, ∑ b : Fin n,
        |(Z a b : ℝ) - (K a b : ℝ)|) ≤
        2 * tail.length * (δ : ℝ) := by
  let δ := criticalPathAmountRat K start sink tail
  let Z := moveAlongSimplePathRat K start tail δ
  have hδpos : 0 < δ := by
    exact criticalPathAmountRat_pos K start sink tail
      hchain hne hsurplus hdeficit
  have hcap := criticalPathAmountRat_le_chain
    K start sink tail hne
  obtain ⟨hZ, hZsupport, hrow, _hfar, hmono, harc⟩ :=
    moveAlongSimplePathRat_spec E K start sink tail δ
      hK hSupport hdiag hends hnodup
      (le_of_lt hδpos) hcap
  have hneq : start ≠ sink := by
    intro heq
    rw [← heq] at hdeficit
    linarith
  let Kr : Fin n → Fin n → ℝ := fun i g => (K i g : ℝ)
  let Zr : Fin n → Fin n → ℝ := fun i g => (Z i g : ℝ)
  have hrowReal : ∀ a,
      rowMass Zr a = rowMass Kr a +
        (if a = sink then (δ : ℝ) else 0) -
        (if a = start then (δ : ℝ) else 0) := by
    intro a
    have hq : rowMassRat Z a = rowMassRat K a +
        (if a = sink then δ else 0) -
        (if a = start then δ else 0) := hrow a
    have hc := congrArg (fun x : ℚ => (x : ℝ)) hq
    by_cases hs : a = sink
    · subst a
      simpa [Ne.symm hneq, rowMassRat_cast, Kr, Zr] using hc
    · by_cases ht : a = start
      · subst a
        simpa [hneq, rowMassRat_cast, Kr, Zr] using hc
      · simpa [hs, ht, rowMassRat_cast, Kr, Zr] using hc
  have hmonoReal : ∀ i g, i ≠ g → Zr i g ≤ Kr i g := by
    intro i g hig
    change (Z i g : ℝ) ≤ (K i g : ℝ)
    exact (Rat.cast_le (K := ℝ)).2 (hmono i g hig)
  have harcReal : ∀ a b, PathArc start tail a b →
      Zr a b = Kr a b - (δ : ℝ) := by
    intro a b hArc
    change (Z a b : ℝ) = (K a b : ℝ) - (δ : ℝ)
    simpa only [Rat.cast_sub] using
      congrArg (fun x : ℚ => (x : ℝ)) (harc a b hArc)
  have hedge := offDiagonalPositiveEntries_mono
    Kr Zr hmonoReal
  have hstartReal : 1 < rowMass Kr start := by
    rw [← rowMassRat_cast]
    exact_mod_cast hsurplus
  have hsinkReal : rowMass Kr sink < 1 := by
    rw [← rowMassRat_cast]
    exact_mod_cast hdeficit
  have hrows := unbalancedRows_mono_of_path
    Kr Zr start sink (δ : ℝ)
      (ne_of_gt hstartReal) (ne_of_lt hsinkReal) hrowReal
  have hprogress : transportMeasure Zr < transportMeasure Kr := by
    rcases criticalPathAmountRat_alternative
      K start sink tail hne with hs | ht | ⟨a, b, hArc, he⟩
    · have hsReal : (δ : ℝ) = rowMass Kr start - 1 := by
        have hq : δ = rowMassRat K start - 1 := hs
        have hc := congrArg (fun x : ℚ => (x : ℝ)) hq
        simpa only [Rat.cast_sub, Rat.cast_one, rowMassRat_cast, Kr] using hc
      have hbalanced := start_not_unbalanced_of_full_transfer
        Kr Zr start sink (δ : ℝ) hneq hsReal hrowReal
      have hproper : unbalancedRows Zr ⊂ unbalancedRows Kr := by
        apply (Finset.ssubset_iff_of_subset hrows).2
        exact ⟨start,
          by simp [unbalancedRows, ne_of_gt hstartReal], hbalanced⟩
      exact transportMeasure_lt_of_row_drop Kr Zr hedge hproper
    · have htReal : (δ : ℝ) = 1 - rowMass Kr sink := by
        have hq : δ = 1 - rowMassRat K sink := ht
        have hc := congrArg (fun x : ℚ => (x : ℝ)) hq
        simpa only [Rat.cast_sub, Rat.cast_one, rowMassRat_cast, Kr] using hc
      have hbalanced := sink_not_unbalanced_of_full_transfer
        Kr Zr start sink (δ : ℝ) hneq htReal hrowReal
      have hproper : unbalancedRows Zr ⊂ unbalancedRows Kr := by
        apply (Finset.ssubset_iff_of_subset hrows).2
        exact ⟨sink,
          by simp [unbalancedRows, ne_of_lt hsinkReal], hbalanced⟩
      exact transportMeasure_lt_of_row_drop Kr Zr hedge hproper
    · have hzero : Zr a b = 0 := by
        have hz := harcReal a b hArc
        have heReal : (δ : ℝ) = Kr a b := by
          exact congrArg (fun x : ℚ => (x : ℝ)) he
        linarith
      have hpos : 0 < Kr a b := by
        have hpathReal : List.IsChain (PositiveArc Kr)
            (start :: tail) := by
          apply hchain.imp
          intro i j hij
          change (0 : ℝ) < (K i j : ℝ)
          exact (Rat.cast_pos (K := ℝ)).2 hij
        exact PathArc.positive Kr hArc hpathReal
      have hproper := offDiagonalPositiveEntries_ssubset_of_zero
        Kr Zr hmonoReal a b (PathArc.ne_of_nodup hArc hnodup)
          hpos hzero
      exact transportMeasure_lt_of_edge_drop Kr Zr hproper hrows
  have hsurplusChange := sum_rowSurplus_eq_sub_of_pathTransfer
    Kr Zr start sink (δ : ℝ) hneq hstartReal hsinkReal
      ((Rat.cast_nonneg (K := ℝ)).2 (le_of_lt hδpos))
      (by
        have hq : δ ≤ rowMassRat K start - 1 :=
          (criticalPathAmountRat_endpoint_bounds K start sink tail).1
        have hc := (Rat.cast_le (K := ℝ)).2 hq
        simpa only [Rat.cast_sub, Rat.cast_one, rowMassRat_cast, Kr] using hc)
      (by
        have hq : δ ≤ 1 - rowMassRat K sink :=
          (criticalPathAmountRat_endpoint_bounds K start sink tail).2
        have hc := (Rat.cast_le (K := ℝ)).2 hq
        simpa only [Rat.cast_sub, Rat.cast_one, rowMassRat_cast, Kr] using hc)
      hrowReal
  have hcost := moveAlongSimplePathRat_l1_le
    K start tail δ (le_of_lt hδpos)
  exact ⟨hδpos, hZ, hZsupport, hprogress,
    hsurplusChange, hcost⟩

end RationalPathMove
end FairDivision.FE.Hardness
