import FairDivision.Finite.ProjectionRanking.ProjectionOrder
import FairDivision.Finite.ProjectionRanking.Replacement

/-! Opposite boundary scores at a common cutoff tie for two translating bands. -/

set_option autoImplicit false

namespace FairDivision.Finite.ProjectionRanking.Extremes

open FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.ProjectionOrder FairDivision.Finite.ProjectionRanking.Replacement

theorem opposite_curve_extremes {I : Type*} (common : Finset I) (x : I → ℝ)
    (lower : I → Prop) [DecidablePred lower] (inside : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (xInjective : Function.Injective x) (dir : Plane) (hdir : dir ≠ (0,0))
    (f e : I) (left : lower f) (right : ¬lower e)
    (extremes :
      ((∀ i ∈ common, lower i → x f < x i) ∧
        (∀ i ∈ common, ¬lower i → x i < x e)) ∨
      ((∀ i ∈ common, lower i → x i < x f) ∧
        (∀ i ∈ common, ¬lower i → x e < x i))) :
    OppositeAtTie common (fun i =>
      projection dir (if lower i then lowerCurve (x i) else upperCurve (x i))) f e := by
  intro a ha b hb ne equal
  let s (i : I) := projection dir (if lower i then lowerCurve (x i) else upperCurve (x i))
  change s a = s b at equal
  change (s f < s a ∧ s a < s e) ∨ (s e < s a ∧ s a < s f)
  have leftForm {i} (hi : lower i) : s i = projection dir (lowerCurve (x i)) := by
    simp only [s, ite_eq_left hi]
  have rightForm {i} (hi : ¬lower i) : s i = projection dir (upperCurve (x i)) := by
    simp only [s, ite_eq_right hi]
  have diff : x a ≠ x b := xInjective.ne ne
  rcases projection_delimiters dir hdir with ⟨_, monotone⟩ | ⟨_, separated⟩
  · have mixed : ∃ l ∈ common, ∃ r ∈ common, lower l ∧ ¬lower r ∧
          s l = s a ∧ s r = s a := by
      have nonEqLower : projection dir (lowerCurve (x a)) ≠ projection dir (lowerCurve (x b)) := by
        rcases lt_or_gt_of_ne diff with ab | ba <;> rcases monotone with mono | anti
        · exact (mono _ _ (inside a) (inside b) ab).1.ne
        · exact (anti _ _ (inside a) (inside b) ab).1.ne.symm
        · exact (mono _ _ (inside b) (inside a) ba).1.ne.symm
        · exact (anti _ _ (inside b) (inside a) ba).1.ne
      have nonEqUpper : projection dir (upperCurve (x a)) ≠ projection dir (upperCurve (x b)) := by
        rcases lt_or_gt_of_ne diff with ab | ba <;> rcases monotone with mono | anti
        · exact (mono _ _ (inside a) (inside b) ab).2.ne
        · exact (anti _ _ (inside a) (inside b) ab).2.ne.symm
        · exact (mono _ _ (inside b) (inside a) ba).2.ne.symm
        · exact (anti _ _ (inside b) (inside a) ba).2.ne
      by_cases al : lower a <;> by_cases bl : lower b
      · exact (nonEqLower (by simpa only [leftForm al, leftForm bl] using equal)).elim
      · exact ⟨a,ha,b,hb,al,bl,rfl,equal.symm⟩
      · exact ⟨b,hb,a,ha,bl,al,equal.symm,rfl⟩
      · exact (nonEqUpper (by simpa only [rightForm al, rightForm bl] using equal)).elim
    obtain ⟨l,hl,r,hr,ll,rr,tieL,tieR⟩ := mixed
    have fLow := leftForm left
    have eHigh := rightForm right
    have lVal := leftForm ll
    have rVal := rightForm rr
    rcases extremes with forward | backward <;> rcases monotone with mono | anti
    · left
      refine ⟨?_,?_⟩
      · rw [← tieL, fLow, lVal]
        exact (mono _ _ (inside f) (inside l) (forward.1 l hl ll)).1
      · rw [← tieR, eHigh, rVal]
        exact (mono _ _ (inside r) (inside e) (forward.2 r hr rr)).2
    · right
      refine ⟨?_,?_⟩
      · rw [← tieR, eHigh, rVal]
        exact (anti _ _ (inside r) (inside e) (forward.2 r hr rr)).2
      · rw [← tieL, fLow, lVal]
        exact (anti _ _ (inside f) (inside l) (forward.1 l hl ll)).1
    · right
      refine ⟨?_,?_⟩
      · rw [← tieR, eHigh, rVal]
        exact (mono _ _ (inside e) (inside r) (backward.2 r hr rr)).2
      · rw [← tieL, fLow, lVal]
        exact (mono _ _ (inside l) (inside f) (backward.1 l hl ll)).1
    · left
      refine ⟨?_,?_⟩
      · rw [← tieL, fLow, lVal]
        exact (anti _ _ (inside l) (inside f) (backward.1 l hl ll)).1
      · rw [← tieR, eHigh, rVal]
        exact (anti _ _ (inside e) (inside r) (backward.2 r hr rr)).2
  · have bandCmp :
        ((∀ l r, lower l → ¬lower r → s l < s r) ∧ 0 < dir.2) ∨
        ((∀ l r, lower l → ¬lower r → s r < s l) ∧ dir.2 < 0) := by
      rcases separated with above | below
      · left
        refine ⟨?_,?_⟩
        · intro l r hl hr
          rw [leftForm hl, rightForm hr]
          exact above _ _ (inside l) (inside r)
        · have horizontal := above 0 0 (by simp) (by simp)
          simp [projection, lowerCurve, upperCurve] at horizontal
          linarith
      · right
        refine ⟨?_,?_⟩
        · intro l r hl hr
          rw [leftForm hl, rightForm hr]
          exact below _ _ (inside l) (inside r)
        · have horizontal := below 0 0 (by simp) (by simp)
          simp [projection, lowerCurve, upperCurve] at horizontal
          linarith
    have sameBand : lower a ↔ lower b := by
      constructor
      · intro al
        by_contra bl
        rcases bandCmp with above | below
        · exact (above.1 a b al bl).ne equal
        · exact (below.1 a b al bl).ne equal.symm
      · intro bl
        by_contra al
        rcases bandCmp with above | below
        · exact (above.1 b a bl al).ne equal.symm
        · exact (below.1 b a bl al).ne equal
    by_cases al : lower a
    · have bl := sameBand.mp al
      have slope := lower_tie_slope dir diff (by simpa only [leftForm al, leftForm bl] using equal)
      have productPositive : 0 < (x f - x a) * (x f - x b) := by
        rcases extremes with forward | backward
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr (forward.1 a ha al))
            (sub_neg.mpr (forward.1 b hb bl))
        · exact mul_pos (sub_pos.mpr (backward.1 a ha al)) (sub_pos.mpr (backward.1 b hb bl))
      have difference : s f - s a = -dir.2 * ((x f - x a) * (x f - x b)) := by
        rw [leftForm left, leftForm al, projection_lower_difference, slope]
        ring
      rcases bandCmp with above | below
      · exact Or.inl ⟨sub_neg.mp (difference ▸ mul_neg_of_neg_of_pos
          (neg_neg_of_pos above.2) productPositive), above.1 a e al right⟩
      · exact Or.inr ⟨below.1 a e al right, sub_pos.mp (difference ▸ mul_pos
          (neg_pos.mpr below.2) productPositive)⟩
    · have bl := mt sameBand.mpr al
      have slope := upper_tie_slope dir diff (by simpa only [rightForm al, rightForm bl] using equal)
      have productPositive : 0 < (x e - x a) * (x e - x b) := by
        rcases extremes with forward | backward
        · exact mul_pos (sub_pos.mpr (forward.2 a ha al)) (sub_pos.mpr (forward.2 b hb bl))
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr (backward.2 a ha al))
            (sub_neg.mpr (backward.2 b hb bl))
      have difference : s e - s a = dir.2 * ((x e - x a) * (x e - x b)) := by
        rw [rightForm right, rightForm al, projection_upper_difference, slope]
        ring
      rcases bandCmp with above | below
      · exact Or.inl ⟨above.1 f a left al, sub_pos.mp
          (difference ▸ mul_pos above.2 productPositive)⟩
      · exact Or.inr ⟨sub_neg.mp (difference ▸ mul_neg_of_neg_of_pos below.2 productPositive),
          below.1 f a left al⟩


end FairDivision.Finite.ProjectionRanking.Extremes
