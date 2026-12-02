import FairDivision.Cake.Algorithms.RankSplit
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! # Physical intervals and marks for the deterministic fallback -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Fallback

open MeasureTheory Set

private theorem eval_mono_right (μ : CakeMeasure) (a : Point) : Monotone (μ.eval a) :=
  fun _ _ h ↦ measureReal_mono (Icc_subset_Icc_right h)

private theorem eval_self (μ : CakeMeasure) (a : Point) : μ.eval a a = 0 := by
  simp [CakeMeasure.eval, Measure.real]

def markQuery {n : ℕ} (profile : Profile n) (i : Agent n) (a b : Point) (m k : ℕ) : CutQuery n :=
  (i, a, (k : ℝ) / m * (profile i).eval a b)

/-- A positive-mass mark cannot be either endpoint, even if cut replies are not unique. -/
theorem markQuery_interior {n : ℕ} (profile : Profile n) (i : Agent n) (a b : Point)
    {m k : ℕ} (hk : 0 < k) (hkm : k < m) (hpos : 0 < (profile i).eval a b) :
    let q := markQuery profile i a b m k
    q.Feasible profile ∧ ∀ y, q.Answers profile y → y ∈ Ioo a b := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkm' : (k : ℝ) < m := by exact_mod_cast hkm
  have hm' := hk'.trans hkm'
  have htarget_pos : 0 < (k : ℝ) / m * (profile i).eval a b :=
    mul_pos (div_pos hk' hm') hpos
  have htarget_lt : (k : ℝ) / m * (profile i).eval a b < (profile i).eval a b :=
    (mul_lt_mul_of_pos_right ((div_lt_one hm').2 hkm') hpos).trans_le (by rw [one_mul])
  have hb : b ≤ (1 : Point) := le_top
  refine ⟨⟨htarget_pos.le, htarget_lt.le.trans (eval_mono_right (profile i) a hb)⟩, ?_⟩
  rintro y ⟨hay, hy⟩
  change (profile i).eval a y = (k : ℝ) / m * (profile i).eval a b at hy
  refine ⟨lt_of_le_of_ne hay ?_, lt_of_not_ge ?_⟩
  · rintro rfl
    rw [eval_self] at hy
    exact htarget_pos.ne' hy.symm
  · intro hby
    exact htarget_lt.not_ge (hy ▸ eval_mono_right (profile i) a hby)

/-- Comparator form of the mark guarantee, which only asks for closed bounds. -/
theorem markQuery_spec {n : ℕ} (profile : Profile n) (i : Agent n) (a b : Point)
    (_hab : a ≤ b) {m k : ℕ} (hk : 0 < k) (hkm : k < m)
    (hpos : 0 < (profile i).eval a b) :
    let q : CutQuery n := (i, a, (k : ℝ) / m * (profile i).eval a b)
    q.Feasible profile ∧ ∀ y, q.Answers profile y → y ∈ Icc a b := by
  obtain ⟨hf, hi⟩ := markQuery_interior profile i a b hk hkm hpos
  exact ⟨hf, fun y hy ↦ Ioo_subset_Icc_self (hi y hy)⟩

/-- A mark records an oracle answer only when the interval mass is nonzero. -/
def IsFallbackMark {n : ℕ} (profile : Profile n) (i : Agent n) (a b : Point) (m k : ℕ)
    (y : Point) : Prop :=
  if (profile i).eval a b = 0 then y = a else (markQuery profile i a b m k).Answers profile y

theorem fallbackMark_spec {n : ℕ} (profile : Profile n) (policy : CutPolicy n)
    (hlegal : policy.Legal profile) (transcript : QueryHistory n) (i : Agent n) (a b : Point)
    {m k : ℕ} (hk : 0 < k) (hkm : k < m) :
    IsFallbackMark profile i a b m k
      (if (profile i).eval a b = 0 then a
       else policy.reply (transcript, markQuery profile i a b m k)) := by
  unfold IsFallbackMark
  split_ifs with h
  · rfl
  · have hp : 0 < (profile i).eval a b := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
    exact hlegal _ _ (markQuery_interior profile i a b hk hkm hp).1

/-- The left child never owns the split point. The right child inherits the
parent's left flag if the split point is its left endpoint. -/
def splitInterval (I : Interval) (x : Point) : Interval × Interval :=
  ((I.1, x, I.2.2.1, false),
    (x, I.2.1, if x = I.1 then I.2.2.1 else true, I.2.2.2))

theorem splitInterval_points (I : Interval) (x : Point) (hx : x ∈ Icc I.1 I.2.1) :
    (splitInterval I x).1.points = I.points ∩ Iio x ∧
    (splitInterval I x).2.points = I.points ∩ Ici x := by
  rcases I with ⟨a, b, l, r⟩
  obtain ⟨hax, hxb⟩ := hx
  constructor
  · ext y
    have h {y : Point} (hy : y < x) : y < b := hy.trans_le hxb
    cases l <;> cases r <;> simp [splitInterval, Interval.points] <;>
      exact fun hy _ ↦ by first | exact h hy | exact (h hy).le
  · ext y
    by_cases he : x = a
    · subst x
      cases l <;> cases r <;> simp [splitInterval, Interval.points] <;>
        exact fun h _ ↦ by first | exact h | exact h.le
    · have hy (hyx : x ≤ y) : a < y := (lt_of_le_of_ne hax (Ne.symm he)).trans_le hyx
      cases l <;> cases r <;> simp [splitInterval, Interval.points, he] <;>
        exact ⟨fun ⟨hx, hb⟩ ↦ ⟨⟨by first | exact hy hx | exact (hy hx).le, hb⟩, hx⟩,
          fun ⟨⟨_, hb⟩, hx⟩ ↦ ⟨hx, hb⟩⟩

theorem splitInterval_spec (I : Interval) (x : Point) (hx : x ∈ Icc I.1 I.2.1) :
    let (L, R) := splitInterval I x
    Disjoint L.points R.points ∧ L.points ∪ R.points = I.points ∧
      x ∉ L.points ∧ (x ∈ R.points ↔ x ∈ I.points) := by
  obtain ⟨hl, hr⟩ := splitInterval_points I x hx
  change Disjoint (splitInterval I x).1.points (splitInterval I x).2.points ∧
    (splitInterval I x).1.points ∪ (splitInterval I x).2.points = I.points ∧
    x ∉ (splitInterval I x).1.points ∧ (x ∈ (splitInterval I x).2.points ↔ x ∈ I.points)
  rw [hl, hr]
  have hd : Disjoint (I.points ∩ Iio x) (I.points ∩ Ici x) := by
    refine Set.disjoint_left.mpr fun y hl' hr' ↦ ?_
    exact (show y < x from hl'.2).not_ge (show x ≤ y from hr'.2)
  refine ⟨hd, ?_, by simp, by simp⟩
  ext y
  simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ici]
  exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ (lt_or_ge y x).imp (And.intro h) (And.intro h)⟩

/-- Deleting either endpoint changes no mass, even for singleton or empty spans. -/
theorem spanMass_eq_eval (μ : CakeMeasure) (I : Interval) :
    μ.measure.real I.points = μ.eval I.1 I.2.1 := by
  rcases I with ⟨a, b, l, r⟩
  change μ.measure.real _ = μ.measure.real (Icc a b)
  cases l <;> cases r
  · exact measureReal_congr Ioo_ae_eq_Icc
  · exact measureReal_congr Ioc_ae_eq_Icc
  · exact measureReal_congr Ico_ae_eq_Icc
  · rfl

private theorem eval_add (μ : CakeMeasure) {a x b : Point} (hx : x ∈ Icc a b) :
    μ.eval a x + μ.eval x b = μ.eval a b := by
  change μ.measure.real (Icc a x) + μ.measure.real (Icc x b) = μ.measure.real (Icc a b)
  rw [← measureReal_congr (μ := μ.measure) (Ico_ae_eq_Icc (a := a) (b := x)),
    ← Ico_union_Icc_eq_Icc hx.1 hx.2]
  exact (measureReal_union (Set.disjoint_left.mpr fun _ hy hz ↦ hy.2.not_ge hz.1)
    measurableSet_Icc).symm

/-- Lift the abstract weak rank bounds to the masses of the owned child pieces. -/
theorem rankedSplit_masses {n : ℕ} (kind : Kind) (profile : Profile n) (I : Interval)
    (left right : Finset (Agent n)) (mark : Agent n → Point) (x : Point) {m k : ℕ}
    (hab : I.1 ≤ I.2.1) (hk : 0 < k) (hkm : k < m)
    (hmark : ∀ i, i ∈ left ∨ i ∈ right → IsFallbackMark profile i I.1 I.2.1 m k (mark i))
    (hrank : RankedSplit kind mark left right x) :
    let (L, R) := splitInterval I x
    (∀ i ∈ left, Meets kind ((k : ℝ) / m * (profile i).measure.real I.points)
      ((profile i).measure.real L.points)) ∧
    (∀ i ∈ right, Meets kind (((m - k : ℕ) : ℝ) / m * (profile i).measure.real I.points)
      ((profile i).measure.real R.points)) := by
  have hmarks (i : Agent n) (hi : i ∈ left ∨ i ∈ right) : mark i ∈ Icc I.1 I.2.1 := by
    have h := hmark i hi
    unfold IsFallbackMark at h
    split at h
    · rw [h]
      exact left_mem_Icc.mpr hab
    · rename_i hne
      have hp : 0 < (profile i).eval I.1 I.2.1 := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      exact Ioo_subset_Icc_self ((markQuery_interior profile i I.1 I.2.1 hk hkm hp).2 _ h)
  have hx : x ∈ Icc I.1 I.2.1 := by
    obtain ⟨i, hi, rfl⟩ := hrank.1
    exact hmarks i (Or.inl hi)
  have hmass (i : Agent n) (hi : i ∈ left ∨ i ∈ right) :
      if (profile i).eval I.1 I.2.1 = 0 then mark i = I.1
      else (profile i).eval I.1 (mark i) = (k : ℝ) / m * (profile i).eval I.1 I.2.1 := by
    have h := hmark i hi
    unfold IsFallbackMark at h
    split_ifs at h ⊢
    · exact h
    · exact h.2
  have h := rankedSplit_weak kind left right (fun i ↦ (profile i).eval I.1 I.2.1)
    (fun i ↦ (profile i).eval x I.2.1) mark (fun i ↦ (profile i).eval I.1) I.1 I.2.1 x m k
    hk hkm hx hmarks (fun i ↦ (eval_mono_right (profile i) I.1).monotoneOn _)
    (fun i ↦ eval_self (profile i) _) hmass (fun i ↦ eval_add (profile i) hx) hrank
  simpa only [spanMass_eq_eval, splitInterval] using h

end FairDivision.Cake.Fallback
