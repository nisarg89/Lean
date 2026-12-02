import FairDivision.Cake.Geometry.DivisionGeometry

/-! Entrywise masses and total length of a complete cake division. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.PieceMass

open MeasureTheory Set DivisionGeometry
open scoped BigOperators ENNReal

variable {n : ℕ}

def pieceWidth (D : Division n) (i : Agent n) : ℝ :=
  (volume : Measure Point).real (D.piece i)

theorem sum_pieceWidth (D : Division n) (hD : D.Complete) :
    ∑ i, pieceWidth D i = 1 := by
  unfold pieceWidth
  rw [← measureReal_iUnion_fintype (complete_pairwise D hD) (measurableSet_piece D)
    (fun _ => measure_ne_top _ _), complete_cover D hD]
  simp [measureReal_def]

def entryWidth (D : Division n) (j : Fin D.1) : ℝ :=
  (volume : Measure Point).real (D.2 j).2.points

theorem piece_mass_eq_entry_sum (D : Division n) (hD : D.Complete)
    (μ : CakeMeasure) (i : Agent n) :
    μ.measure.real (D.piece i) =
      ∑ j : Fin D.1, if (D.2 j).1 = i then μ.measure.real (D.2 j).2.points else 0 := by
  classical
  let selected (j : Fin D.1) := if (D.2 j).1 = i then (D.2 j).2.points else ∅
  have hp : Pairwise (Function.onFun Disjoint selected) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro x hj hk
    unfold selected at hj hk
    split at hj <;> split at hk <;> try contradiction
    obtain ⟨_, _, hu⟩ := hD x
    exact hjk ((hu j hj).trans (hu k hk).symm)
  have hm (j : Fin D.1) : MeasurableSet (selected j) := by
    unfold selected
    split
    · exact measurableSet_interval _
    · exact MeasurableSet.empty
  change μ.measure.real (⋃ j, selected j) = _
  rw [measureReal_iUnion_fintype hp hm (fun _ => measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro j _
  unfold selected
  split <;> simp

private def lengthValuation : CakeMeasure :=
  ⟨volume, inferInstance, inferInstance⟩

theorem pieceWidth_eq_entry_sum (D : Division n) (hD : D.Complete) (i : Agent n) :
    pieceWidth D i = ∑ j : Fin D.1, if (D.2 j).1 = i then entryWidth D j else 0 :=
  piece_mass_eq_entry_sum D hD lengthValuation i

theorem interval_bounds (I : Interval) :
    Ioo I.1 I.2.1 ⊆ I.points ∧ I.points ⊆ Icc I.1 I.2.1 := by
  constructor
  · intro x hx
    change (if I.2.2.1 then I.1 ≤ x else I.1 < x) ∧
      (if I.2.2.2 then x ≤ I.2.1 else x < I.2.1)
    constructor
    · split
      · exact hx.1.le
      · exact hx.1
    · split
      · exact hx.2.le
      · exact hx.2
  · intro x hx
    change (if I.2.2.1 then I.1 ≤ x else I.1 < x) ∧
      (if I.2.2.2 then x ≤ I.2.1 else x < I.2.1) at hx
    obtain ⟨hl, hr⟩ := hx
    constructor
    · split at hl
      · exact hl
      · exact hl.le
    · split at hr
      · exact hr
      · exact hr.le

theorem interval_measure_eval (I : Interval) (μ : CakeMeasure) :
    μ.measure.real I.points = μ.eval I.1 I.2.1 := by
  apply le_antisymm (measureReal_mono (interval_bounds I).2)
  exact ((measureReal_congr (Ioo_ae_eq_Icc (μ := μ.measure))).symm.le).trans
    (measureReal_mono (interval_bounds I).1)

theorem interval_volume_eq_sub (I : Interval) (hI : I.1 ≤ I.2.1) :
    (volume : Measure Point).real I.points = I.2.1.val - I.1.val := by
  change lengthValuation.measure.real I.points = _
  rw [interval_measure_eval I lengthValuation]
  change ((volume : Measure Point) (Icc I.1 I.2.1)).toReal = _
  rw [unitInterval.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hI)]

theorem interval_subset_piece (D : Division n) (j : Fin D.1) :
    (D.2 j).2.points ⊆ D.piece (D.2 j).1 := by
  intro x hx
  exact mem_iUnion.mpr ⟨j, by simpa using hx⟩

end FairDivision.Cake.PieceMass
