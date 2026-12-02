import FairDivision.Finite.ProjectionRanking.Model

/-! Order, separation, and tie bounds for projections of the two item curves. -/

set_option autoImplicit false

namespace FairDivision.Finite.ProjectionRanking.ProjectionOrder

open FairDivision.Finite.ProjectionRanking.Model

theorem continuous_direction : Continuous direction := by
  unfold direction
  exact (Real.Angle.continuous_cos.comp
    (AddCircle.continuous_equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero
      (by positivity))).prodMk (Real.Angle.continuous_sin.comp
    (AddCircle.continuous_equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero
      (by positivity)))

theorem direction_nonzero (u : FairDivision.Finite.ProjectionRanking.Model.Circle) : direction u ≠ (0, 0) := by
  intro eqZero
  let angle : Real.Angle :=
    AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero (by positivity) u
  have hcos : angle.cos = 0 := congrArg Prod.fst eqZero
  have hsin : angle.sin = 0 := congrArg Prod.snd eqZero
  have unit := Real.Angle.cos_sq_add_sin_sq angle
  norm_num [hcos, hsin] at unit

theorem direction_halfTurn (u : FairDivision.Finite.ProjectionRanking.Model.Circle) :
    direction (halfTurn u) = (-(direction u).1, -(direction u).2) := by
  unfold direction halfTurn
  simp only [map_add, AddCircle.equivAddCircle_apply_mk, inv_one, one_mul]
  have scale : (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi := by ring
  rw [scale]
  exact Prod.ext (Real.Angle.cos_add_pi _) (Real.Angle.sin_add_pi _)

theorem abscissa_mem {m : ℕ} (j : Fin m) : abscissa j ∈ Set.Icc (0 : ℝ) 1 := by
  have num_lt : (j.val : ℝ) < (m : ℝ) := by exact_mod_cast j.isLt
  refine ⟨by unfold abscissa; positivity, ?_⟩
  simpa only [abscissa, div_le_iff₀ (show (0 : ℝ) < (m : ℝ) + 3 by positivity), one_mul]
    using (show (j.val : ℝ) + 1 ≤ (m : ℝ) + 3 by linarith)

theorem abscissa_strictMono (m : ℕ) : StrictMono (abscissa (m := m)) := by
  intro i j hij
  apply (div_lt_div_iff_of_pos_right (show (0 : ℝ) < (m : ℝ) + 3 by positivity)).2
  exact add_lt_add_left (by exact_mod_cast hij : (i.val : ℝ) < (j.val : ℝ)) 1

theorem projection_lower_difference (dir : Plane) (x y : ℝ) :
    projection dir (lowerCurve y) - projection dir (lowerCurve x) =
      (y - x) * (dir.1 - dir.2 * (x + y)) := by
  unfold projection lowerCurve
  ring

theorem projection_upper_difference (dir : Plane) (x y : ℝ) :
    projection dir (upperCurve y) - projection dir (upperCurve x) =
      (y - x) * (dir.1 + dir.2 * (x + y)) := by
  unfold projection upperCurve
  ring

theorem projection_delimiters (dir : Plane) (hdir : dir ≠ (0, 0)) :
    ((2 * |dir.2| < |dir.1|) ∧
      ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → x < y →
          projection dir (lowerCurve x) < projection dir (lowerCurve y) ∧
          projection dir (upperCurve x) < projection dir (upperCurve y)) ∨
        (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → x < y →
          projection dir (lowerCurve y) < projection dir (lowerCurve x) ∧
          projection dir (upperCurve y) < projection dir (upperCurve x)))) ∨
    (|dir.1| ≤ 2 * |dir.2| ∧
      ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        projection dir (lowerCurve x) < projection dir (upperCurve y)) ∨
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        projection dir (upperCurve y) < projection dir (lowerCurve x)))) := by
  have nearBounds (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      -(2 * |dir.2|) ≤ dir.2 * (x + y) ∧ dir.2 * (x + y) ≤ 2 * |dir.2| := by
    have bound : |dir.2 * (x + y)| ≤ 2 * |dir.2| := by
      rw [abs_mul, abs_of_nonneg (add_nonneg hx.1 hy.1), mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [hx.2, hy.2]) (abs_nonneg _)
    exact abs_le.mp bound
  rcases lt_or_ge (2 * |dir.2|) |dir.1| with larger | smaller
  · left
    refine ⟨larger, ?_⟩
    rcases le_or_gt 0 dir.1 with positive | negative
    · left
      rw [abs_of_nonneg positive] at larger
      intro x y hx hy hxy
      obtain ⟨lo, hi⟩ := nearBounds x y hx hy
      constructor <;> apply sub_pos.mp
      · rw [projection_lower_difference]
        exact mul_pos (sub_pos.mpr hxy) (by linarith)
      · rw [projection_upper_difference]
        exact mul_pos (sub_pos.mpr hxy) (by linarith)
    · right
      rw [abs_of_neg negative] at larger
      intro x y hx hy hxy
      obtain ⟨lo, hi⟩ := nearBounds x y hx hy
      constructor <;> apply sub_neg.mp
      · rw [projection_lower_difference]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (by linarith)
      · rw [projection_upper_difference]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (by linarith)
  · right
    refine ⟨smaller, ?_⟩
    have bne : dir.2 ≠ 0 := by
      intro zero
      rw [zero, abs_zero, mul_zero] at smaller
      exact hdir (Prod.ext (abs_eq_zero.mp (le_antisymm smaller (abs_nonneg _))) zero)
    have farBounds (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
        -(2 * |dir.2|) ≤ dir.1 * (y - x) ∧ dir.1 * (y - x) ≤ 2 * |dir.2| := by
      have unitBound : |y - x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2, hy.1],
        by linarith [hx.1, hy.2]⟩
      have h : |dir.1 * (y - x)| ≤ 2 * |dir.2| := by
        rw [abs_mul]
        calc
          |dir.1| * |y - x| ≤ |dir.1| * 1 := mul_le_mul_of_nonneg_left unitBound (abs_nonneg _)
          _ ≤ _ := by simpa only [mul_one] using smaller
      exact abs_le.mp h
    rcases lt_or_gt_of_ne bne with negative | positive
    · right
      intro x y hx hy
      obtain ⟨lo, hi⟩ := farBounds x y hx hy
      rw [abs_of_neg negative] at hi
      apply sub_neg.mp
      have difference : projection dir (upperCurve y) - projection dir (lowerCurve x) =
          dir.1 * (y - x) + dir.2 * (4 + x ^ 2 + y ^ 2) := by
        unfold projection upperCurve lowerCurve
        ring
      rw [difference]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg negative.le (sq_nonneg x),
        mul_nonpos_of_nonpos_of_nonneg negative.le (sq_nonneg y)]
    · left
      intro x y hx hy
      obtain ⟨lo, hi⟩ := farBounds x y hx hy
      rw [abs_of_pos positive] at lo
      apply sub_pos.mp
      have difference : projection dir (upperCurve y) - projection dir (lowerCurve x) =
          dir.1 * (y - x) + dir.2 * (4 + x ^ 2 + y ^ 2) := by
        unfold projection upperCurve lowerCurve
        ring
      rw [difference]
      nlinarith [mul_nonneg positive.le (sq_nonneg x), mul_nonneg positive.le (sq_nonneg y)]

theorem lower_tie_slope (dir : Plane) {x y : ℝ} (hne : x ≠ y)
    (heq : projection dir (lowerCurve x) = projection dir (lowerCurve y)) :
    dir.1 = dir.2 * (x + y) := by
  have productZero : (y - x) * (dir.1 - dir.2 * (x + y)) = 0 := by
    rw [← projection_lower_difference, heq, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp productZero).resolve_left (sub_ne_zero.mpr hne.symm))

theorem upper_tie_slope (dir : Plane) {x y : ℝ} (hne : x ≠ y)
    (heq : projection dir (upperCurve x) = projection dir (upperCurve y)) :
    dir.1 = -(dir.2 * (x + y)) := by
  have productZero : (y - x) * (dir.1 + dir.2 * (x + y)) = 0 := by
    rw [← projection_upper_difference, heq, sub_self]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp productZero).resolve_left (sub_ne_zero.mpr hne.symm))

theorem curve_tie_card {I : Type*} [DecidableEq I] (items : Finset I) (coord : I → ℝ)
    (lower : I → Prop) [DecidablePred lower]
    (inside : ∀ i ∈ items, coord i ∈ Set.Icc (0 : ℝ) 1)
    (injective : Set.InjOn coord (↑items : Set I)) (dir : Plane) (hdir : dir ≠ (0, 0))
    (level : ℝ) : (items.filter (fun i => projection dir
      (if lower i then lowerCurve (coord i) else upperCurve (coord i)) = level)).card ≤ 2 := by
  let point (i : I) := if lower i then lowerCurve (coord i) else upperCurve (coord i)
  change (items.filter (fun i => projection dir (point i) = level)).card ≤ 2
  classical
  by_contra! many
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp many
  obtain ⟨mi, hi⟩ := Finset.mem_filter.mp hi
  obtain ⟨mj, hj⟩ := Finset.mem_filter.mp hj
  obtain ⟨mk, hk⟩ := Finset.mem_filter.mp hk
  rcases projection_delimiters dir hdir with ⟨_, monotone⟩ | ⟨close, separated⟩
  · have differentBands {x y : I} (hx : x ∈ items) (hy : y ∈ items) (hne : x ≠ y)
        (heq : projection dir (point x) = projection dir (point y)) :
        lower x ≠ lower y := by
      intro same
      have first (x y : I) (hx : x ∈ items) (hy : y ∈ items) (hlt : coord x < coord y) :
          projection dir (lowerCurve (coord x)) ≠ projection dir (lowerCurve (coord y)) ∧
          projection dir (upperCurve (coord x)) ≠ projection dir (upperCurve (coord y)) := by
        rcases monotone with mono | anti
        · obtain ⟨l, u⟩ := mono _ _ (inside x hx) (inside y hy) hlt
          exact ⟨l.ne, u.ne⟩
        · obtain ⟨l, u⟩ := anti _ _ (inside x hx) (inside y hy) hlt
          exact ⟨l.ne.symm, u.ne.symm⟩
      have neq := fun equal : coord x = coord y => hne (injective hx hy equal)
      have pairs :
          projection dir (lowerCurve (coord x)) ≠ projection dir (lowerCurve (coord y)) ∧
          projection dir (upperCurve (coord x)) ≠ projection dir (upperCurve (coord y)) := by
        rcases lt_or_gt_of_ne neq with ordered | reversed
        · exact first x y hx hy ordered
        · obtain ⟨lo, up⟩ := first y x hy hx reversed
          exact ⟨lo.symm, up.symm⟩
      by_cases low : lower x
      · have lowY : lower y := same ▸ low
        exact pairs.1 (by simpa only [point, ite_eq_left low, ite_eq_left lowY] using heq)
      · have highY : ¬lower y := same ▸ low
        exact pairs.2 (by simpa only [point, ite_eq_right low, ite_eq_right highY] using heq)
    have dij := differentBands mi mj hij (hi.trans hj.symm)
    have dik := differentBands mi mk hik (hi.trans hk.symm)
    have djk := differentBands mj mk hjk (hj.trans hk.symm)
    by_cases a : lower i <;> by_cases b : lower j <;>
      by_cases c : lower k <;> simp_all
  · have bne : dir.2 ≠ 0 := by
      intro zero
      rw [zero, abs_zero, mul_zero] at close
      exact hdir (Prod.ext (abs_eq_zero.mp (le_antisymm close (abs_nonneg _))) zero)
    have sameBand {x y : I} (hxMem : x ∈ items) (hyMem : y ∈ items)
        (heq : projection dir (point x) = projection dir (point y)) :
        (lower x) ↔ (lower y) := by
      have mixed (a b : I) (ha : a ∈ items) (hb : b ∈ items) (la : lower a) (ub : ¬lower b) :
          projection dir (point a) ≠ projection dir (point b) := by
        simp only [point, ite_eq_left la, ite_eq_right ub]
        rcases separated with above | below
        · exact (above _ _ (inside a ha) (inside b hb)).ne
        · exact (below _ _ (inside a ha) (inside b hb)).ne.symm
      exact ⟨fun hx => by_contra (fun hy => mixed x y hxMem hyMem hx hy heq),
        fun hy => by_contra (fun hx => mixed y x hyMem hxMem hy hx heq.symm)⟩
    have sameIJ := sameBand mi mj (hi.trans hj.symm)
    have sameIK := sameBand mi mk (hi.trans hk.symm)
    have ixj := fun eq : coord i = coord j => hij (injective mi mj eq)
    have ixk := fun eq : coord i = coord k => hik (injective mi mk eq)
    apply hjk
    apply injective mj mk
    have cancel : dir.2 * (coord i + coord j) =
        dir.2 * (coord i + coord k) := by
      by_cases low : lower i
      · have lj := sameIJ.mp low
        have lk := sameIK.mp low
        simp only [point, ite_eq_left low, ite_eq_left lj, ite_eq_left lk] at hi hj hk
        exact (lower_tie_slope dir ixj (hi.trans hj.symm)).symm.trans
          (lower_tie_slope dir ixk (hi.trans hk.symm))
      · have uj := mt sameIJ.mpr low
        have uk := mt sameIK.mpr low
        simp only [point, ite_eq_right low, ite_eq_right uj, ite_eq_right uk] at hi hj hk
        exact neg_injective ((upper_tie_slope dir ixj (hi.trans hj.symm)).symm.trans
          (upper_tie_slope dir ixk (hi.trans hk.symm)))
    exact add_left_cancel (mul_left_cancel₀ bne cancel)

theorem real_tie_card {m : ℕ} (dir : Plane) (hdir : dir ≠ (0, 0)) (level : ℝ) :
    (Finset.univ.filter (fun j : Fin m => projection dir (realPoint j) = level)).card ≤ 2 :=
  curve_tie_card Finset.univ abscissa (fun j : Fin m => j.val < m / 2)
    (fun j _ => abscissa_mem j) (abscissa_strictMono m).injective.injOn dir hdir level


end FairDivision.Finite.ProjectionRanking.ProjectionOrder
