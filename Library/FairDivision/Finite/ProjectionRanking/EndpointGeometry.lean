import FairDivision.Finite.ProjectionRanking.ProjectionOrder

/-! At either terminal stock, the origin is opposite the pivot at every
common tie. This avoids choosing a point separately for each secant. -/

set_option autoImplicit false

namespace FairDivision.Finite.ProjectionRanking.EndpointGeometry

open FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.ProjectionOrder

theorem origin_opposite_at_pivot_tie {m : ℕ} (dir : Plane) (hdir : dir ≠ (0,0))
    (f a b : Fin m) (pivot : f.val = m / 2)
    (distinct : a ≠ b)
    (together : (a.val < m / 2 ∧ b.val < m / 2) ∨
      (f.val < a.val ∧ f.val < b.val))
    (tie : projection dir (realPoint a) = projection dir (realPoint b)) :
    (projection dir (0,0) < projection dir (realPoint a) ∧
      projection dir (realPoint a) < projection dir (realPoint f)) ∨
    (projection dir (realPoint f) < projection dir (realPoint a) ∧
      projection dir (realPoint a) < projection dir (0,0)) := by
  let s (j : Fin m) := projection dir (realPoint j)
  have origin : projection dir (0,0) = 0 := by simp [projection]
  rw [origin]
  change (0 < s a ∧ s a < s f) ∨ (s f < s a ∧ s a < 0)
  have fu : ¬ f.val < m / 2 := by omega
  have xin : abscissa a ≠ abscissa b := (abscissa_strictMono m).injective.ne distinct
  have aPos : 0 < abscissa a := by unfold abscissa; positivity
  have bPos : 0 < abscissa b := by unfold abscissa; positivity
  have prodBound : abscissa a * abscissa b ≤ 1 := by
    have ah := (abscissa_mem a).2
    have bh := (abscissa_mem b).2
    calc
      abscissa a * abscissa b ≤ 1 * abscissa b := mul_le_mul_of_nonneg_right ah bPos.le
      _ ≤ 1 := by simpa using bh
  have combined :
      ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
        s a = dir.2 * c ∧ s f - s a = dir.2 * d ∧ dir.2 ≠ 0 := by
    rcases together with ⟨al,bl⟩ | ⟨fa,fb⟩
    · have slope : dir.1 = dir.2 * (abscissa a + abscissa b) :=
        lower_tie_slope dir xin (by simpa only [realPoint, ite_eq_left al, ite_eq_left bl] using tie)
      have nonzero : dir.2 ≠ 0 := by
        intro eq
        exact hdir (Prod.ext (by simpa only [eq, zero_mul] using slope) eq)
      refine ⟨abscissa a * abscissa b,
        (abscissa a + abscissa b) * abscissa f +
          4 + abscissa f ^ 2 - abscissa a * abscissa b,
        mul_pos aPos bPos, ?_, ?_, ?_, nonzero⟩
      · have p := mul_nonneg (add_nonneg aPos.le bPos.le) (abscissa_mem f).1
        linarith [sq_nonneg (abscissa f)]
      · simp only [s, realPoint, ite_eq_left al, projection, lowerCurve, slope]
        ring
      · simp only [s, realPoint, ite_eq_left al, ite_eq_right fu,
          projection, lowerCurve, upperCurve, slope]
        ring
    · have au : ¬ a.val < m / 2 := by omega
      have bu : ¬ b.val < m / 2 := by omega
      have slope : dir.1 = -(dir.2 * (abscissa a + abscissa b)) :=
        upper_tie_slope dir xin (by simpa only [realPoint, ite_eq_right au, ite_eq_right bu] using tie)
      have nonzero : dir.2 ≠ 0 := by
        intro eq
        exact hdir (Prod.ext (by simpa only [eq, zero_mul, neg_zero] using slope) eq)
      have l : abscissa f < abscissa a := abscissa_strictMono m fa
      have r : abscissa f < abscissa b := abscissa_strictMono m fb
      refine ⟨4 - abscissa a * abscissa b,
        (abscissa f - abscissa a) * (abscissa f - abscissa b), by linarith,
        mul_pos_of_neg_of_neg (sub_neg.mpr l) (sub_neg.mpr r), ?_, ?_, nonzero⟩
      · simp only [s, realPoint, ite_eq_right au, projection, upperCurve, slope]
        ring
      · simp only [s, realPoint, ite_eq_right au, ite_eq_right fu, projection, upperCurve, slope]
        ring
  obtain ⟨c,d,hc,hd,aScore,diff,notZero⟩ := combined
  rcases lt_or_gt_of_ne notZero with neg | pos
  · right
    refine ⟨sub_neg.mp ?_, ?_⟩
    · rw [diff]
      exact mul_neg_of_neg_of_pos neg hd
    · rw [aScore]
      exact mul_neg_of_neg_of_pos neg hc
  · left
    refine ⟨?_, sub_pos.mp ?_⟩
    · rw [aScore]
      exact mul_pos pos hc
    · rw [diff]
      exact mul_pos pos hd


end FairDivision.Finite.ProjectionRanking.EndpointGeometry
