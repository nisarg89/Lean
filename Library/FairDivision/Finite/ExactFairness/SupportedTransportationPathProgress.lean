import FairDivision.Finite.ExactFairness.SupportedTransportationPathFacts
import FairDivision.Finite.ExactFairness.SupportedTransportationSurplusChange

/-!
# A strictly progressing supported path move

One simple positive-entry path from a surplus row to a deficit row yields
an allowed column-preserving transfer. Choosing the minimum endpoint
and edge capacity makes a finite measure decrease, while the total
surplus falls by exactly the transferred mass.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- A critical positive path transfer preserves feasibility, strictly
lowers the finite termination measure, and pays at most two units of
entrywise L¹ distance per traversed arc and unit of mass. -/
theorem exists_critical_pathStep {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (K : Fin n → Fin n → ℝ) (start sink : Fin n)
    (tail : List (Fin n))
    (hK : IsColumnStochastic K) (hSupport : SupportedOn E K)
    (hdiag : ∀ j, E j j)
    (hends : (start :: tail).getLast (List.cons_ne_nil _ _) = sink)
    (hnodup : (start :: tail).Nodup)
    (hchain : List.IsChain (PositiveArc K) (start :: tail))
    (hne : tail ≠ [])
    (hsurplus : 1 < rowMass K start)
    (hdeficit : rowMass K sink < 1) :
    ∃ (δ : ℝ) (Z : Fin n → Fin n → ℝ),
      0 < δ ∧ IsColumnStochastic Z ∧ SupportedOn E Z ∧
      transportMeasure Z < transportMeasure K ∧
      (∑ i : Fin n, rowSurplus Z i) =
        (∑ i : Fin n, rowSurplus K i) - δ ∧
      (∑ a : Fin n, ∑ b : Fin n, |Z a b - K a b|) ≤
        2 * tail.length * δ := by
  have hneq : start ≠ sink := by
    intro h
    rw [← h] at hdeficit
    linarith
  have hsourcePos : 0 < rowMass K start - 1 := by linarith
  have hsinkPos : 0 < 1 - rowMass K sink := by linarith
  obtain ⟨δ, hδpos, hδs, hδt, hcap, hcritical⟩ :=
    exists_critical_pathTransferAmount K start tail hchain hne
      (rowMass K start - 1) (1 - rowMass K sink)
      hsourcePos hsinkPos
  obtain ⟨Z, hZ, hZsupport, hrow, _hfar, hmono,
      harc, hl1⟩ :=
    exists_moveAlongSimplePath E K start sink tail δ
      hK hSupport hdiag hends hnodup (le_of_lt hδpos) hcap
  have hedge : offDiagonalPositiveEntries Z ⊆
      offDiagonalPositiveEntries K :=
    offDiagonalPositiveEntries_mono K Z hmono
  have hrowmono : unbalancedRows Z ⊆ unbalancedRows K :=
    unbalancedRows_mono_of_path K Z start sink δ
      (ne_of_gt hsurplus) (ne_of_lt hdeficit) hrow
  have hmeasure : transportMeasure Z < transportMeasure K := by
    rcases hcritical with hδsEq | hδtEq | ⟨a, b, hArc, hδarc⟩
    · have hbalanced := start_not_unbalanced_of_full_transfer
        K Z start sink δ hneq hδsEq hrow
      have hproper : unbalancedRows Z ⊂ unbalancedRows K := by
        apply (Finset.ssubset_iff_of_subset hrowmono).2
        exact ⟨start, by simp [unbalancedRows, ne_of_gt hsurplus],
          hbalanced⟩
      exact transportMeasure_lt_of_row_drop K Z hedge hproper
    · have hbalanced := sink_not_unbalanced_of_full_transfer
        K Z start sink δ hneq hδtEq hrow
      have hproper : unbalancedRows Z ⊂ unbalancedRows K := by
        apply (Finset.ssubset_iff_of_subset hrowmono).2
        exact ⟨sink, by simp [unbalancedRows, ne_of_lt hdeficit],
          hbalanced⟩
      exact transportMeasure_lt_of_row_drop K Z hedge hproper
    · have hzero : Z a b = 0 := by
        have h := harc a b hArc
        linarith
      have hproper : offDiagonalPositiveEntries Z ⊂
          offDiagonalPositiveEntries K :=
        offDiagonalPositiveEntries_ssubset_of_zero K Z hmono
          a b (PathArc.ne_of_nodup hArc hnodup)
          (by linarith) hzero
      exact transportMeasure_lt_of_edge_drop K Z hproper hrowmono
  have hsurplusChange := sum_rowSurplus_eq_sub_of_pathTransfer
    K Z start sink δ hneq hsurplus hdeficit
      (le_of_lt hδpos) hδs hδt hrow
  exact ⟨δ, Z, hδpos, hZ, hZsupport, hmeasure,
    hsurplusChange, hl1⟩

end FairDivision.Finite
