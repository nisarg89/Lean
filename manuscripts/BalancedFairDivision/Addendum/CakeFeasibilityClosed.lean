import BalancedFairDivision.Addendum.CakePhysicalPieces
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Maps.Proper.Basic

namespace BalancedFairDivision.Addendum.CakeFeasibilityClosed

open Set

theorem isClosed_feasible {Parent Witness Threshold : Type*}
    [TopologicalSpace Parent] [TopologicalSpace Witness] [TopologicalSpace Threshold]
    [CompactSpace Witness] {partition : Set (Parent × Witness)}
    (hpartition : IsClosed partition) (agreement : Set (Threshold × Witness))
    (hagreement : IsClosed agreement) :
    IsClosed {pair : Parent × Threshold |
      ∃ witness : Witness, (pair.1, witness) ∈ partition ∧ (pair.2, witness) ∈ agreement} := by
  have hclosed : IsClosed {entry : (Parent × Threshold) × Witness |
      (entry.1.1, entry.2) ∈ partition ∧ (entry.1.2, entry.2) ∈ agreement} :=
    (hpartition.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (hagreement.preimage (continuous_fst.snd.prodMk continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ hclosed using 1
  ext pair
  constructor
  · rintro ⟨witness, hw⟩
    exact ⟨(pair, witness), hw, rfl⟩
  · rintro ⟨⟨_, witness⟩, hw, rfl⟩
    exact ⟨witness, hw⟩

open CakePhysicalPieces MeasureTheory
open scoped ENNReal BigOperators

private theorem finiteVolume (cake : CakeSet) : volume cake.val ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono cake.property.2)

private noncomputable def setIndicator (cake : CakeSet) : Lp ℝ 1 (volume : Measure ℝ) :=
  indicatorConstLp 1 cake.property.1 (finiteVolume cake) 1

noncomputable def indicator : Piece → Lp ℝ 1 (volume : Measure ℝ) :=
  SeparationQuotient.lift setIndicator fun first second h =>
    (indicatorConstLp_inj first.property.1 (finiteVolume first)
      second.property.1 (finiteVolume second) one_ne_zero).2
      ((mk_eq_mk_iff first second).1 (SeparationQuotient.mk_eq_mk.2 h))

private theorem indicator_mk (cake : CakeSet) :
    indicator (SeparationQuotient.mk cake) = setIndicator cake :=
  SeparationQuotient.lift_mk _ _

theorem isometry_indicator : Isometry indicator := by
  apply isometry_iff_dist_eq.mpr
  intro first second
  obtain ⟨first, rfl⟩ := SeparationQuotient.surjective_mk first
  obtain ⟨second, rfl⟩ := SeparationQuotient.surjective_mk second
  rw [indicator_mk, indicator_mk, dist_mk]
  unfold setIndicator
  rw [dist_indicatorConstLp_eq_norm, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp [measureReal_def]

abbrev Q (n a : ℕ) := ↥(piece '' fixedLength ((a : ℝ) / n))

local instance (n a : ℕ) : CompactSpace (Q n a) :=
  isCompact_iff_compactSpace.mp (isCompact_fixedLengthPieces _)

def IsPartition {n a : ℕ} (parent : Q n a) (children : Fin a → Q n 1) : Prop :=
  (∑ child, indicator (children child).val) = indicator parent.val

theorem isClosed_partition (n a : ℕ) :
    IsClosed {pair : Q n a × (Fin a → Q n 1) | IsPartition pair.1 pair.2} := by
  apply isClosed_eq
  · exact continuous_finsetSum _ fun child _ =>
      isometry_indicator.continuous.comp (continuous_subtype_val.comp
        ((continuous_apply child).comp continuous_snd))
  · exact isometry_indicator.continuous.comp (continuous_subtype_val.comp continuous_fst)

def feasible {n a : ℕ} {lower upper : ℝ} (value : Q n 1 → ℝ) :
    Set (Q n a × Icc lower upper) :=
  {pair | ∃ children : Fin a → Q n 1, IsPartition pair.1 children ∧
    ∀ child, value (children child) = pair.2.val}

theorem isClosed_feasibleCake {n a : ℕ} {lower upper : ℝ} {value : Q n 1 → ℝ}
    (hvalue : Continuous value) : IsClosed (feasible (a := a) (lower := lower) (upper := upper) value) := by
  change IsClosed {pair : Q n a × Icc lower upper | ∃ children : Fin a → Q n 1,
    IsPartition pair.1 children ∧ ∀ child, value (children child) = pair.2.val}
  refine isClosed_feasible (isClosed_partition n a)
    {pair : Icc lower upper × (Fin a → Q n 1) | ∀ child, value (pair.2 child) = pair.1.val} ?_
  have hclosed (child : Fin a) : IsClosed {pair : Icc lower upper × (Fin a → Q n 1) |
      value (pair.2 child) = pair.1.val} :=
    isClosed_eq (hvalue.comp ((continuous_apply child).comp continuous_snd))
      (continuous_subtype_val.comp continuous_fst)
  convert isClosed_iInter hclosed using 1
  ext pair
  simp

theorem isClosed_feasibleThresholds {n a : ℕ} {lower upper : ℝ} {value : Q n 1 → ℝ}
    (hvalue : Continuous value) :
    IsClosed {threshold : Icc lower upper | ∃ parent : Q n a,
      (parent, threshold) ∈ feasible value} := by
  convert isClosedMap_snd_of_compactSpace _ (isClosed_feasibleCake hvalue) using 1
  ext threshold
  constructor
  · rintro ⟨parent, hparent⟩
    exact ⟨(parent, threshold), hparent, rfl⟩
  · rintro ⟨⟨parent, _⟩, hparent, rfl⟩
    exact ⟨parent, hparent⟩

theorem feasible_threshold_bounds {n a : ℕ} {lower upper minimum maximum : ℝ}
    {value : Q n 1 → ℝ} (ha : 0 < a) (hmin : ∀ child, minimum ≤ value child)
    (hmax : ∀ child, value child ≤ maximum) {pair : Q n a × Icc lower upper}
    (hpair : pair ∈ feasible value) : pair.2.val ∈ Icc minimum maximum := by
  obtain ⟨children, _, hvalues⟩ := hpair
  let child : Fin a := ⟨0, ha⟩
  rw [← hvalues child]
  exact ⟨hmin _, hmax _⟩

theorem feasible_excludes_boundary {n a : ℕ} {lower upper minimum maximum : ℝ}
    {value : Q n 1 → ℝ} (ha : 0 < a) (hmin : ∀ child, minimum ≤ value child)
    (hmax : ∀ child, value child ≤ maximum) (hlower : lower < minimum)
    (hupper : maximum < upper) {pair : Q n a × Icc lower upper}
    (hpair : pair ∈ feasible value) : pair.2.val ∈ Ioo lower upper := by
  have hbounds := feasible_threshold_bounds ha hmin hmax hpair
  exact ⟨hlower.trans_le hbounds.1, hbounds.2.trans_lt hupper⟩

end BalancedFairDivision.Addendum.CakeFeasibilityClosed
