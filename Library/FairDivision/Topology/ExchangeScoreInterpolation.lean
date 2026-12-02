import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FairDivision.Topology.ExchangeScoreInterpolation

noncomputable section

def blend (start finish weight : ℝ) : ℝ :=
  start + weight * (finish - start)

private theorem blend_one (start finish : ℝ) : blend start finish 1 = finish := by
  unfold blend
  ring

def quarterScore (u w z : ℝ) : ℝ := max u (min w z)

def firstHalfScore (hasDummy : Bool) (u w z t : ℝ) : ℝ :=
  if hasDummy then blend u (max u w) (2 * t)
  else if t ≤ 1 / 4 then blend u (quarterScore u w z) (4 * t)
  else blend (quarterScore u w z) (max u w) (4 * t - 1)

private theorem firstHalfScore_quarter (u w z : ℝ) :
    firstHalfScore false u w z (1 / 4) = quarterScore u w z := by
  rw [firstHalfScore, ite_eq_right (by decide), ite_eq_left le_rfl,
    show (4 : ℝ) * (1 / 4) = 1 by norm_num, blend_one]

private theorem blend_bounds {start finish weight : ℝ} (ordered : start ≤ finish)
    (nonneg : 0 ≤ weight) (leOne : weight ≤ 1) :
    start ≤ blend start finish weight ∧ blend start finish weight ≤ finish := by
  have difference := sub_nonneg.mpr ordered
  constructor
  · unfold blend
    linarith only [mul_nonneg nonneg difference]
  · unfold blend
    nlinarith only [mul_nonneg (sub_nonneg.mpr leOne) difference]

private theorem quarter_bounds (u w z : ℝ) :
    u ≤ quarterScore u w z ∧ quarterScore u w z ≤ max u w :=
  ⟨le_max_left _ _, max_le (le_max_left _ _) ((min_le_left _ _).trans (le_max_right _ _))⟩

theorem firstHalfScore_bounds (hasDummy : Bool) (u w z : ℝ) {t : ℝ}
    (nonneg : 0 ≤ t) (leHalf : t ≤ 1 / 2) :
    u ≤ firstHalfScore hasDummy u w z t ∧ firstHalfScore hasDummy u w z t ≤ max u w := by
  cases hasDummy
  · have bounds := quarter_bounds u w z
    by_cases early : t ≤ 1 / 4
    · have segment := blend_bounds bounds.1 (by linarith : 0 ≤ 4 * t) (by linarith)
      rw [firstHalfScore, ite_eq_right (by decide), ite_eq_left early]
      exact ⟨segment.1, segment.2.trans bounds.2⟩
    · have segment := blend_bounds bounds.2 (by linarith [not_le.mp early] : 0 ≤ 4 * t - 1)
        (by linarith)
      rw [firstHalfScore, ite_eq_right (by decide), ite_eq_right early]
      exact ⟨bounds.1.trans segment.1, segment.2⟩
  · have segment := blend_bounds (le_max_left u w) (by linarith : 0 ≤ 2 * t) (by linarith)
    simpa [firstHalfScore] using segment

theorem firstHalfScore_le_other_of_lt (hasDummy : Bool) (u w z : ℝ) {t : ℝ}
    (nonneg : 0 ≤ t) (leHalf : t ≤ 1 / 2) (raised : u < firstHalfScore hasDummy u w z t) :
    firstHalfScore hasDummy u w z t ≤ w := by
  rcases le_total w u with ordered | ordered
  · have upper := (firstHalfScore_bounds hasDummy u w z nonneg leHalf).2
    rw [max_eq_left ordered] at upper
    exact (raised.not_ge upper).elim
  · simpa [max_eq_right ordered] using (firstHalfScore_bounds hasDummy u w z nonneg leHalf).2

theorem firstHalfScore_le_intersection_of_lt (u w z : ℝ) {t : ℝ}
    (nonneg : 0 ≤ t) (leQuarter : t ≤ 1 / 4) (raised : u < firstHalfScore false u w z t) :
    firstHalfScore false u w z t ≤ z := by
  have upper : firstHalfScore false u w z t ≤ quarterScore u w z := by
    rw [firstHalfScore, ite_eq_right (by decide), ite_eq_left leQuarter]
    exact (blend_bounds (quarter_bounds u w z).1 (by linarith : 0 ≤ 4 * t) (by linarith)).2
  unfold quarterScore at upper
  have ordered : u ≤ min w z := by
    by_contra! opposite
    rw [max_eq_left opposite.le] at upper
    exact raised.not_ge upper
  exact upper.trans (by rw [max_eq_right ordered]; exact min_le_right _ _)

theorem min_other_intersection_le_firstHalfScore (u w z : ℝ) {t : ℝ}
    (geQuarter : 1 / 4 ≤ t) (leHalf : t ≤ 1 / 2) :
    min w z ≤ firstHalfScore false u w z t := by
  by_cases early : t ≤ 1 / 4
  · have atQuarter : t = 1 / 4 := le_antisymm early geQuarter
    rw [atQuarter, firstHalfScore_quarter]
    exact le_max_right _ _
  · have lower : quarterScore u w z ≤ firstHalfScore false u w z t := by
      rw [firstHalfScore, ite_eq_right (by decide), ite_eq_right early]
      exact (blend_bounds (quarter_bounds u w z).2 (by linarith : 0 ≤ 4 * t - 1) (by linarith)).1
    exact (le_max_right u (min w z)).trans lower

def exchangeScore (hasDummy : Bool) (u w z t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then firstHalfScore hasDummy u w z t
  else firstHalfScore hasDummy w u z (1 - t)

private theorem firstHalfScore_zero (hasDummy : Bool) (u w z : ℝ) :
    firstHalfScore hasDummy u w z 0 = u := by
  cases hasDummy <;> norm_num [firstHalfScore, blend]

private theorem firstHalfScore_midpoint (hasDummy : Bool) (u w z : ℝ) :
    firstHalfScore hasDummy u w z (1 / 2) = max u w := by
  cases hasDummy
  · rw [firstHalfScore, ite_eq_right (by decide), ite_eq_right (by norm_num),
      show (4 : ℝ) * (1 / 2) - 1 = 1 by norm_num, blend_one]
  · rw [firstHalfScore, ite_eq_left (by decide), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      blend_one]

theorem exchangeScore_reverse (hasDummy : Bool) (u w z t : ℝ) :
    exchangeScore hasDummy u w z t = exchangeScore hasDummy w u z (1 - t) := by
  unfold exchangeScore
  rcases lt_trichotomy t (1 / 2) with earlier | atHalf | later
  · rw [ite_eq_left earlier.le, ite_eq_right (show ¬ 1 - t ≤ 1 / 2 by linarith),
      show 1 - (1 - t) = t by ring]
  · subst t
    simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ite_eq_left le_rfl,
      firstHalfScore_midpoint, max_comm]
  · rw [ite_eq_right later.not_ge, ite_eq_left (show 1 - t ≤ 1 / 2 by linarith)]

theorem exchangeScore_zero (hasDummy : Bool) (u w z : ℝ) :
    exchangeScore hasDummy u w z 0 = u := by
  rw [exchangeScore, ite_eq_left (by norm_num), firstHalfScore_zero]

theorem exchangeScore_quarter (u w z : ℝ) :
    exchangeScore false u w z (1 / 4) = quarterScore u w z := by
  rw [exchangeScore, ite_eq_left (by norm_num), firstHalfScore_quarter]

theorem exchangeScore_midpoint (hasDummy : Bool) (u w z : ℝ) :
    exchangeScore hasDummy u w z (1 / 2) = max u w := by
  rw [exchangeScore, ite_eq_left le_rfl, firstHalfScore_midpoint]

theorem exchangeScore_threeQuarters (u w z : ℝ) :
    exchangeScore false u w z (3 / 4) = quarterScore w u z := by
  rw [exchangeScore_reverse, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num, exchangeScore_quarter]

theorem exchangeScore_one (hasDummy : Bool) (u w z : ℝ) :
    exchangeScore hasDummy u w z 1 = w := by
  rw [exchangeScore_reverse, sub_self, exchangeScore_zero]

private theorem continuous_blend (start finish : ℝ) : Continuous (blend start finish) :=
  continuous_const.add (continuous_id.mul continuous_const)

private theorem continuous_firstHalfScore (hasDummy : Bool) (u w z : ℝ) :
    Continuous (firstHalfScore hasDummy u w z) := by
  cases hasDummy
  · change Continuous (fun t : ℝ => if t ≤ 1 / 4 then blend u (quarterScore u w z) (4 * t)
      else blend (quarterScore u w z) (max u w) (4 * t - 1))
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact (continuous_blend _ _).comp (continuous_const.mul continuous_id)
    · exact (continuous_blend _ _).comp ((continuous_const.mul continuous_id).sub continuous_const)
    · intro t atQuarter
      change t = 1 / 4 at atQuarter
      subst t
      unfold blend
      ring
  · exact (continuous_blend _ _).comp (continuous_const.mul continuous_id)

theorem continuous_exchangeScore (hasDummy : Bool) (u w z : ℝ) :
    Continuous (exchangeScore hasDummy u w z) := by
  unfold exchangeScore
  refine Continuous.if_le (continuous_firstHalfScore _ _ _ _) ?_ continuous_id continuous_const ?_
  · exact (continuous_firstHalfScore _ _ _ _).comp (continuous_const.sub continuous_id)
  · intro t atHalf
    change t = 1 / 2 at atHalf
    subst t
    simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, firstHalfScore_midpoint, max_comm]

structure HalfWitnesses {Observer : Type*} (hasDummy : Bool)
    (u w z score : Observer → ℝ) (owner : Observer) (t : ℝ) : Prop where
  lower_from_start : ∀ observer, u observer ≤ score observer
  short_or_full : score owner = u owner ∨ (u owner < score owner ∧ score owner ≤ w owner)
  shorten_to_start : hasDummy = false → t ≤ 1 / 4 → u owner < score owner → score owner ≤ z owner
  shorten_to_finish : hasDummy = false → 1 / 4 ≤ t → u owner < score owner →
    score owner ≤ w owner ∧ ∀ observer, w observer ≤ score observer ∨ z observer ≤ score observer

private theorem firstHalfScore_witnesses {Observer : Type*} (hasDummy : Bool)
    (u w z : Observer → ℝ) (owner : Observer) {t : ℝ} (nonneg : 0 ≤ t) (leHalf : t ≤ 1 / 2) :
    HalfWitnesses hasDummy u w z
      (fun observer => firstHalfScore hasDummy (u observer) (w observer) (z observer) t) owner t := by
  have lower observer := (firstHalfScore_bounds hasDummy (u observer) (w observer) (z observer)
    nonneg leHalf).1
  have upper := firstHalfScore_le_other_of_lt hasDummy (u owner) (w owner) (z owner) nonneg leHalf
  refine ⟨lower, ?_, ?_, ?_⟩
  · rcases (lower owner).eq_or_lt with equal | raised
    · exact Or.inl equal.symm
    · exact Or.inr ⟨raised, upper raised⟩
  · intro noDummy leQuarter raised
    subst hasDummy
    exact firstHalfScore_le_intersection_of_lt (u owner) (w owner) (z owner) nonneg leQuarter raised
  · intro noDummy geQuarter raised
    subst hasDummy
    refine ⟨upper raised, fun observer => min_le_iff.mp ?_⟩
    exact min_other_intersection_le_firstHalfScore (u observer) (w observer) (z observer)
      geQuarter leHalf

theorem exchangeScore_left_witnesses {Observer : Type*} (hasDummy : Bool)
    (u w z : Observer → ℝ) (owner : Observer) {t : ℝ} (nonneg : 0 ≤ t) (leHalf : t ≤ 1 / 2) :
    HalfWitnesses hasDummy u w z
      (fun observer => exchangeScore hasDummy (u observer) (w observer) (z observer) t) owner t := by
  simpa only [exchangeScore, ite_eq_left leHalf] using
    firstHalfScore_witnesses hasDummy u w z owner nonneg leHalf

theorem exchangeScore_right_witnesses {Observer : Type*} (hasDummy : Bool)
    (u w z : Observer → ℝ) (owner : Observer) {t : ℝ} (geHalf : 1 / 2 ≤ t) (leOne : t ≤ 1) :
    HalfWitnesses hasDummy w u z
      (fun observer => exchangeScore hasDummy (u observer) (w observer) (z observer) t)
      owner (1 - t) := by
  have reflected :
      (fun observer => exchangeScore hasDummy (u observer) (w observer) (z observer) t) =
        (fun observer => exchangeScore hasDummy (w observer) (u observer) (z observer) (1 - t)) :=
    funext fun observer => exchangeScore_reverse hasDummy (u observer) (w observer) (z observer) t
  rw [reflected]
  exact exchangeScore_left_witnesses hasDummy w u z owner (by linarith) (by linarith)


end

end FairDivision.Topology.ExchangeScoreInterpolation
