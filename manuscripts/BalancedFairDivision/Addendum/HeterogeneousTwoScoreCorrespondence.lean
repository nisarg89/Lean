import BalancedFairDivision.Addendum.HeterogeneousTwoSupport
import Mathlib.Topology.Semicontinuity.Michael

/-!
# Score brackets for admissible two-interval roundings

The lower section at a fixed threshold excludes the closed admission locus of
each bundle that cannot bracket that threshold.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.HeterogeneousTwoScoreCorrespondence

open Set FairDivision.Finite.AdmissibleRounding
open FairDivision.Cake.NecklaceItemOverlaps HeterogeneousTwoSupport
open FairDivision.Topology.ConstrainedNecklace.Configuration

private def Brackets {m : ℕ} (q : ℕ) (v : Finset (Fin m) → ℝ)
    (A : Finset (Fin m)) (t : ℝ) : Prop :=
  ∃ L U,
    IsDeletionWitness (q - 1) (HasAtMostIntervals 2) A L ∧
    IsDeletionWitness (q - 1) (HasAtMostIntervals 2) A U ∧
    v L ≤ t ∧ t ≤ v U

/-- The scores bracketed by restricted residuals of every admissible rounding of this row. -/
def rowScores {m : ℕ} (n : ℕ) (v : Finset (Fin m) → ℝ) (row : Fin m → ℝ) : Set ℝ :=
  {t | ∀ A, ThresholdAdmissible row (roundingEpsilon n m) (m / n) (upperSize n m) A →
    Brackets (upperSize n m) v A t}

/-- The scores of a position at a point of the balanced cake slice. -/
def bracketedScores {n m : ℕ} (v : Finset (Fin m) → ℝ)
    (position : Fin n) (point : slice n) : Set ℝ :=
  rowScores n v (overlap point.val position)

theorem isClosed_thresholdAdmissible {m : ℕ} (ε : ℝ) (s q : ℕ) (A : Finset (Fin m)) :
    IsClosed {row : Fin m → ℝ | ThresholdAdmissible row ε s q A} := by
  let included : Set (Fin m → ℝ) :=
    ⋂ g : {g : Fin m // g ∈ A}, {row | ε ≤ row g.val}
  let omitted : Set (Fin m → ℝ) :=
    ⋂ g : {g : Fin m // g ∉ A}, {row | row g.val ≤ 1 - ε}
  have admission : {row : Fin m → ℝ | ThresholdAdmissible row ε s q A} =
      {row : Fin m → ℝ | A.card = s ∨ A.card = q} ∩ (included ∩ omitted) := by
    ext row
    simp only [included, omitted, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨size, mustInclude, allowedItems⟩
      refine ⟨size, fun g => ?_, fun g => ?_⟩
      · exact (Finset.mem_filter.mp (allowedItems g.property)).2
      · apply le_of_not_gt
        intro h
        exact g.property (mustInclude (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · rintro ⟨size, includeBound, omitBound⟩
      refine ⟨size, ?_, ?_⟩
      · intro g hg
        by_contra absent
        exact (not_lt_of_ge (omitBound ⟨g, absent⟩)) (Finset.mem_filter.mp hg).2
      · intro g hg
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, includeBound ⟨g, hg⟩⟩
  rw [admission]
  have includedClosed : IsClosed included :=
    isClosed_iInter fun g => isClosed_le continuous_const (continuous_apply g.val)
  have omittedClosed : IsClosed omitted :=
    isClosed_iInter fun g => isClosed_le (continuous_apply g.val) continuous_const
  exact isClosed_const.inter (includedClosed.inter omittedClosed)

theorem isClosed_admissible_points {n m : ℕ} (position : Fin n) (A : Finset (Fin m)) :
    IsClosed {point : slice n | ThresholdAdmissible (overlap point.val position)
      (roundingEpsilon n m) (m / n) (upperSize n m) A} := by
  have rowContinuous : Continuous (fun point : slice n => overlap (m := m) point.val position) :=
    continuous_pi fun item => (continuous_overlap position item).comp continuous_subtype_val
  exact (isClosed_thresholdAdmissible (roundingEpsilon n m) (m / n) (upperSize n m) A).preimage
    rowContinuous

theorem hasOpenLowerSections_rowScores {m : ℕ} (n : ℕ) (v : Finset (Fin m) → ℝ) :
    HasOpenLowerSections (rowScores n v) := by
  rw [hasOpenLowerSections_iff_isOpen]
  intro t
  let Bad := {A : Finset (Fin m) // ¬ Brackets (upperSize n m) v A t}
  have section_eq : {row | t ∈ rowScores n v row} =
      (⋃ A : Bad, {row | ThresholdAdmissible row (roundingEpsilon n m)
        (m / n) (upperSize n m) A.val})ᶜ := by
    ext row
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro good A admissible
      exact A.property (good A.val admissible)
    · intro avoidsBad A admissible
      by_contra bad
      exact avoidsBad ⟨A, bad⟩ admissible
  rw [section_eq]
  exact (isClosed_iUnion_of_finite fun A : Bad =>
    isClosed_thresholdAdmissible (roundingEpsilon n m) (m / n) (upperSize n m) A.val).isOpen_compl

theorem convex_rowScores {m : ℕ} (n : ℕ) (v : Finset (Fin m) → ℝ) (row : Fin m → ℝ) :
    Convex ℝ (rowScores n v row) := by
  rw [convex_iff_ordConnected, Set.ordConnected_iff]
  intro x hx y hy _ t between A admissible
  obtain ⟨L, _, hL, _, hxLower, _⟩ := hx A admissible
  obtain ⟨_, U, _, hU, _, hyUpper⟩ := hy A admissible
  exact ⟨L, U, hL, hU, hxLower.trans between.1, between.2.trans hyUpper⟩


end FairDivision.BF.Addendum.HeterogeneousTwoScoreCorrespondence
