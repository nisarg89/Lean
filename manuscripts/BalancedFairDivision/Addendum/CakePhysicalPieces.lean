import BalancedFairDivision.Addendum.CakeGeometry
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Physical cake pieces, identified up to Lebesgue-null differences. -/

open Set MeasureTheory
open scoped ENNReal symmDiff

namespace BalancedFairDivision.Addendum.CakePhysicalPieces

def CakeSet := {s : Set ℝ // MeasurableSet s ∧ s ⊆ Icc (0 : ℝ) 1}

private theorem volume_ne_top (piece : CakeSet) : volume piece.val ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono piece.property.2)

private theorem symmDiff_ne_top (first second : CakeSet) :
    volume (first.val ∆ second.val) ≠ ∞ :=
  measure_symmDiff_ne_top (volume_ne_top first) (volume_ne_top second)

noncomputable instance : PseudoMetricSpace CakeSet where
  dist first second := (volume (first.val ∆ second.val)).toReal
  dist_self piece := by simp
  dist_comm first second := by rw [symmDiff_comm]
  dist_triangle first middle last :=
    measureReal_symmDiff_le last.val (volume_ne_top first) (volume_ne_top middle)

abbrev Piece := SeparationQuotient CakeSet

theorem dist_mk (first second : CakeSet) :
    dist (SeparationQuotient.mk first : Piece) (SeparationQuotient.mk second) =
      (volume (first.val ∆ second.val)).toReal := rfl

theorem mk_eq_mk_iff (first second : CakeSet) :
    (SeparationQuotient.mk first : Piece) = SeparationQuotient.mk second ↔
      first.val =ᵐ[volume] second.val := by
  rw [← dist_eq_zero, dist_mk, ENNReal.toReal_eq_zero_iff,
    or_iff_left (symmDiff_ne_top first second), measure_symmDiff_eq_zero_iff]

abbrev Endpoints := ℝ × ℝ × ℝ × ℝ

abbrev Ordered (ends : Endpoints) : Prop :=
  0 ≤ ends.1 ∧ ends.1 ≤ ends.2.1 ∧ ends.2.1 ≤ ends.2.2.1 ∧
    ends.2.2.1 ≤ ends.2.2.2 ∧ ends.2.2.2 ≤ 1

def endpointLength (ends : Endpoints) : ℝ :=
  (ends.2.1 - ends.1) + (ends.2.2.2 - ends.2.2.1)

def endpointSet (ends : Endpoints) : Set ℝ :=
  Icc ends.1 ends.2.1 ∪ Icc ends.2.2.1 ends.2.2.2

def cakeSet (ends : {ends : Endpoints // Ordered ends}) : CakeSet :=
  ⟨endpointSet ends.val, CakeGeometry.measurableSet_twoIntervals .., by
    have ⟨hstart, _, hgap, _, hfinish⟩ := ends.property
    intro point hpoint
    rcases hpoint with hpoint | hpoint
    · exact ⟨hstart.trans hpoint.1, hpoint.2.trans (hgap.trans
        (ends.property.2.2.2.1.trans hfinish))⟩
    · exact ⟨(hstart.trans (ends.property.2.1.trans hgap)).trans hpoint.1,
        hpoint.2.trans hfinish⟩⟩

noncomputable def piece (ends : {ends : Endpoints // Ordered ends}) : Piece :=
  SeparationQuotient.mk (cakeSet ends)

theorem lipschitz_piece : LipschitzWith 4 piece := by
  refine LipschitzWith.of_dist_le_mul fun first second => ?_
  rw [piece, piece, dist_mk]
  change (volume (endpointSet first.val ∆ endpointSet second.val)).toReal ≤
    4 * dist first.val second.val
  have h₁ : dist first.val.1 second.val.1 ≤ dist first.val second.val := by
    simp only [Prod.dist_eq]; exact le_max_left _ _
  have h₂ : dist first.val.2.1 second.val.2.1 ≤ dist first.val second.val := by
    simp only [Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : dist first.val.2.2.1 second.val.2.2.1 ≤ dist first.val second.val := by
    simp only [Prod.dist_eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₄ : dist first.val.2.2.2 second.val.2.2.2 ≤ dist first.val second.val := by
    simp only [Prod.dist_eq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  calc
    _ ≤ _ := CakeGeometry.volume_twoIntervals_symmDiff_le ..
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
        ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
        ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.dist_eq, ← Real.dist_eq, ← Real.dist_eq, ← Real.dist_eq]
      linarith

theorem continuous_piece : Continuous piece := lipschitz_piece.continuous

def fixedLength (length : ℝ) : Set {ends : Endpoints // Ordered ends} :=
  {ends | endpointLength ends.val = length}

theorem isCompact_fixedLength (length : ℝ) : IsCompact (fixedLength length) := by
  apply (Topology.IsInducing.subtypeVal : Topology.IsInducing
    (Subtype.val : {ends : Endpoints // Ordered ends} → Endpoints)).isCompact_iff.mpr
  have h₁ : Continuous (fun ends : Endpoints => ends.1) := continuous_fst
  have h₂ : Continuous (fun ends : Endpoints => ends.2.1) := continuous_fst.comp continuous_snd
  have h₃ : Continuous (fun ends : Endpoints => ends.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have h₄ : Continuous (fun ends : Endpoints => ends.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hclosed : IsClosed {ends : Endpoints | Ordered ends ∧ endpointLength ends = length} :=
    (isClosed_le continuous_const h₁).inter ((isClosed_le h₁ h₂).inter
      ((isClosed_le h₂ h₃).inter ((isClosed_le h₃ h₄).inter
        (isClosed_le h₄ continuous_const)))) |>.inter
      (isClosed_eq ((h₂.sub h₁).add (h₄.sub h₃)) continuous_const)
  have heq : Subtype.val '' fixedLength length =
      {ends : Endpoints | Ordered ends ∧ endpointLength ends = length} := by
    ext ends
    constructor
    · rintro ⟨⟨_, hord⟩, hlen, rfl⟩
      exact ⟨hord, hlen⟩
    · rintro ⟨hord, hlen⟩
      exact ⟨⟨ends, hord⟩, hlen, rfl⟩
  refine heq.symm ▸ (isCompact_Icc (a := ((0, 0, 0, 0) : Endpoints))
    (b := (1, 1, 1, 1))).of_isClosed_subset hclosed ?_
  intro ends hends
  rcases hends.1 with ⟨hstart, hfirst, hgap, hsecond, hfinish⟩
  exact ⟨⟨hstart, hstart.trans hfirst, hstart.trans (hfirst.trans hgap),
    hstart.trans (hfirst.trans (hgap.trans hsecond))⟩,
    ⟨hfirst.trans (hgap.trans (hsecond.trans hfinish)), hgap.trans (hsecond.trans hfinish),
      hsecond.trans hfinish, hfinish⟩⟩

theorem isCompact_fixedLengthPieces (length : ℝ) : IsCompact (piece '' fixedLength length) :=
  (isCompact_fixedLength length).image continuous_piece

end BalancedFairDivision.Addendum.CakePhysicalPieces
