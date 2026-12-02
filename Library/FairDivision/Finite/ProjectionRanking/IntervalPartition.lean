import FairDivision.Finite.ProjectionRanking.ProjectionOrder
import FairDivision.Finite.ProjectionRanking.TopHalves

/-! Projected half stocks give two line intervals in each real row. -/

set_option autoImplicit false

namespace FairDivision.Finite.ProjectionRanking.IntervalPartition

open FairDivision FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.ProjectionOrder FairDivision.Finite.ProjectionRanking.TopHalves

private def Contiguous {m : ℕ} (S : Finset (Fin m)) : Prop :=
  ∀ ⦃i j k⦄, i ≤ j → j ≤ k → i ∈ S → k ∈ S → j ∈ S

private theorem interval_contiguous {m a b : ℕ} : Contiguous (itemInterval m a b) := by
  intro i j k ij jk hi hk
  simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hi hk ⊢
  omega

private theorem contiguous_interval {m : ℕ} {S : Finset (Fin m)} (h : Contiguous S) :
    ∃ a b, itemInterval m a b = S := by
  classical
  by_cases ne : S.Nonempty
  · let first := S.min' ne
    let last := S.max' ne
    refine ⟨first.val, last.val + 1, ?_⟩
    ext j
    simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_add_one_iff]
    exact ⟨fun jBounds => h jBounds.1 jBounds.2
      (Finset.min'_mem S ne) (Finset.max'_mem S ne),
      fun hj => ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩⟩
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    exact ⟨0, 0, by simp [empty, itemInterval]⟩

private theorem two_of_intervals {m a b c d : ℕ} :
    HasAtMostIntervals 2 (itemInterval m a b ∪ itemInterval m c d) := by
  refine ⟨{(a,b),(c,d)}, Finset.card_le_two, ?_⟩
  simp only [Finset.biUnion_insert, Finset.singleton_biUnion]

private theorem two_of_contiguous_union {m : ℕ} {A B : Finset (Fin m)}
    (ha : Contiguous A) (hb : Contiguous B) : HasAtMostIntervals 2 (A ∪ B) := by
  obtain ⟨a,b,rfl⟩ := contiguous_interval ha
  obtain ⟨c,d,rfl⟩ := contiguous_interval hb
  exact two_of_intervals

private theorem interval_remove_contiguous {m a b : ℕ} {C : Finset (Fin m)}
    (h : Contiguous C) : HasAtMostIntervals 2 (itemInterval m a b \ C) := by
  obtain ⟨c,d,rfl⟩ := contiguous_interval h
  have formula : itemInterval m a b \ itemInterval m c d =
      itemInterval m a (min b c) ∪ itemInterval m (max a d) b := by
    ext j
    simp only [Finset.mem_sdiff, itemInterval, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_union, Nat.lt_min, Nat.max_le]
    omega
  rw [formula]
  exact two_of_intervals

private theorem concave_middle {a k c x y z : ℝ} (hk : k < 0) (hxy : x < y) (hyz : y < z) :
    a * x + k * x^2 + c < a * y + k * y^2 + c ∨
      a * z + k * z^2 + c < a * y + k * y^2 + c := by
  by_contra! contrary
  have before : (y - x) * (a + k * (x + y)) ≤ 0 := by nlinarith only [contrary.1]
  have after : 0 ≤ (z - y) * (a + k * (y + z)) := by nlinarith only [contrary.2]
  have before' : a + k * (x + y) ≤ 0 := by
    by_contra! pos
    exact (not_lt_of_ge before) (mul_pos (sub_pos.mpr hxy) pos)
  have after' : 0 ≤ a + k * (y + z) := by
    by_contra! neg
    exact (not_lt_of_ge after) (mul_neg_of_pos_of_neg (sub_pos.mpr hyz) neg)
  have drop := mul_neg_of_neg_of_pos hk (sub_pos.mpr (hxy.trans hyz))
  nlinarith only [before', after', drop]

private theorem selected_band_contiguous {m : ℕ} {A B S : Finset (Fin m)}
    {s : Fin m → ℝ} (hS : Contiguous S) (cover : S ⊆ A ∪ B)
    (top : ∀ a ∈ A, ∀ b ∈ B, s b ≤ s a)
    (middle : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k →
      s i < s j ∨ s k < s j) :
    Contiguous (A ∩ S) := by
  intro i j k ij jk hi hk
  obtain ⟨hiA, hiS⟩ := Finset.mem_inter.mp hi
  obtain ⟨hkA, hkS⟩ := Finset.mem_inter.mp hk
  have hjS := hS ij jk hiS hkS
  refine Finset.mem_inter.mpr ⟨?_, hjS⟩
  rcases eq_or_lt_of_le ij with equal | less
  · exact equal ▸ hiA
  rcases eq_or_lt_of_le jk with equal | later
  · exact equal.symm ▸ hkA
  rcases Finset.mem_union.mp (cover hjS) with accepted | rejected
  · exact accepted
  rcases middle i hiS j hjS k hkS less later with early | late
  · exact (early.not_ge (top i hiA j rejected)).elim
  · exact (late.not_ge (top k hkA j rejected)).elim

private theorem monotone_band_rows {m : ℕ} {A B S : Finset (Fin m)}
    {s : Fin m → ℝ} (hS : Contiguous S) (cover : S ⊆ A ∪ B)
    (top : ∀ a ∈ A, ∀ b ∈ B, s b ≤ s a)
    (mono :
      (∀ i ∈ S, ∀ j ∈ S, i < j → s i < s j) ∨
      (∀ i ∈ S, ∀ j ∈ S, i < j → s j < s i)) :
    Contiguous (A ∩ S) ∧ Contiguous (B ∩ S) := by
  have reverseCover : S ⊆ B ∪ A := by simpa only [Finset.union_comm] using cover
  refine ⟨selected_band_contiguous hS cover top ?_,
    selected_band_contiguous (s := fun i => -s i) hS reverseCover
      (fun i hi j hj => neg_le_neg (top j hj i hi)) ?_⟩
  · intro i hi j hj k hk ij jk
    exact mono.elim (fun increasing => Or.inl (increasing i hi j hj ij))
      (fun decreasing => Or.inr (decreasing j hj k hk jk))
  · intro i hi j hj k hk ij jk
    exact mono.elim (fun increasing => Or.inr (neg_lt_neg (increasing j hj k hk jk)))
      (fun decreasing => Or.inl (neg_lt_neg (decreasing i hi j hj ij)))

private theorem shapes_nonneg_vertical {m a b c d : ℕ} {A B : Finset (Fin m)}
    (dir : Plane) (hdir : dir ≠ (0, 0)) (hvertical : 0 ≤ dir.2)
    (leftEnd : b ≤ m / 2) (rightStart : m / 2 ≤ c)
    (cover : A ∪ B = itemInterval m a b ∪ itemInterval m c d) (hdisjoint : Disjoint A B)
    (top : ∀ i ∈ A, ∀ j ∈ B,
      projection dir (realPoint j) ≤ projection dir (realPoint i)) :
    HasAtMostIntervals 2 A ∧ HasAtMostIntervals 2 B := by
  let L := itemInterval m a b
  let R := itemInterval m c d
  let s (i : Fin m) := projection dir (realPoint i)
  change A ∪ B = L ∪ R at cover
  have leftCovered : L ⊆ A ∪ B := cover.symm ▸ Finset.subset_union_left
  have rightCovered : R ⊆ A ∪ B := cover.symm ▸ Finset.subset_union_right
  have revRightCovered : R ⊆ B ∪ A := by simpa only [Finset.union_comm] using rightCovered
  have leftForm {i} (hi : i ∈ L) : s i = projection dir (lowerCurve (abscissa i)) := by
    have bound : i.val < b := (Finset.mem_filter.mp hi).2.2
    have lane : i.val < m / 2 := bound.trans_le leftEnd
    simp only [s, realPoint, ite_eq_left lane]
  have rightForm {i} (hi : i ∈ R) : s i = projection dir (upperCurve (abscissa i)) := by
    have bound : c ≤ i.val := (Finset.mem_filter.mp hi).2.1
    have lane : ¬i.val < m / 2 := not_lt_of_ge (rightStart.trans bound)
    simp only [s, realPoint, ite_eq_right lane]
  rcases projection_delimiters dir hdir with ⟨_, monotone⟩ | ⟨vertical, separated⟩
  · have monoL :
        (∀ i ∈ L, ∀ j ∈ L, i < j → s i < s j) ∨
        (∀ i ∈ L, ∀ j ∈ L, i < j → s j < s i) := by
      rcases monotone with h | h
      · left
        intro i hi j hj ij
        rw [leftForm hi, leftForm hj]
        exact (h _ _ (abscissa_mem i) (abscissa_mem j) (abscissa_strictMono m ij)).1
      · right
        intro i hi j hj ij
        rw [leftForm hi, leftForm hj]
        exact (h _ _ (abscissa_mem i) (abscissa_mem j) (abscissa_strictMono m ij)).1
    have monoR :
        (∀ i ∈ R, ∀ j ∈ R, i < j → s i < s j) ∨
        (∀ i ∈ R, ∀ j ∈ R, i < j → s j < s i) := by
      rcases monotone with h | h
      · left
        intro i hi j hj ij
        rw [rightForm hi, rightForm hj]
        exact (h _ _ (abscissa_mem i) (abscissa_mem j) (abscissa_strictMono m ij)).2
      · right
        intro i hi j hj ij
        rw [rightForm hi, rightForm hj]
        exact (h _ _ (abscissa_mem i) (abscissa_mem j) (abscissa_strictMono m ij)).2
    obtain ⟨LA, LB⟩ := monotone_band_rows interval_contiguous leftCovered top monoL
    obtain ⟨RA, RB⟩ := monotone_band_rows interval_contiguous rightCovered top monoR
    have splitA : A = (A ∩ L) ∪ (A ∩ R) := by
      rw [← Finset.inter_union_distrib_left, ← cover]
      exact (Finset.inter_eq_left.mpr Finset.subset_union_left).symm
    have splitB : B = (B ∩ L) ∪ (B ∩ R) := by
      rw [← Finset.inter_union_distrib_left, ← cover]
      exact (Finset.inter_eq_left.mpr Finset.subset_union_right).symm
    rw [splitA, splitB]
    exact ⟨two_of_contiguous_union LA RA, two_of_contiguous_union LB RB⟩
  · have positive : 0 < dir.2 := by
      by_contra! notPositive
      have zero := le_antisymm notPositive hvertical
      rw [zero, abs_zero, mul_zero] at vertical
      exact hdir (Prod.ext (abs_eq_zero.mp (le_antisymm vertical (abs_nonneg _))) zero)
    have above : ∀ i ∈ L, ∀ j ∈ R, s i < s j := by
      rcases separated with result | impossible
      · intro i hi j hj
        rw [leftForm hi, rightForm hj]
        exact result _ _ (abscissa_mem i) (abscissa_mem j)
      · have contradiction := impossible 0 0 (by simp) (by simp)
        simp [projection, lowerCurve, upperCurve] at contradiction
        linarith
    have LA : Contiguous (A ∩ L) := by
      apply selected_band_contiguous interval_contiguous leftCovered top
      intro i hi j hj k hk ij jk
      change s i < s j ∨ s k < s j
      rw [leftForm hi, leftForm hj, leftForm hk]
      have middle := concave_middle (a := dir.1) (k := -dir.2) (c := 0) (neg_neg_of_pos positive)
        (abscissa_strictMono m ij) (abscissa_strictMono m jk)
      simpa only [projection, lowerCurve, mul_neg, neg_mul, add_zero] using middle
    have RB : Contiguous (B ∩ R) := by
      apply selected_band_contiguous (s := fun i => -s i) interval_contiguous revRightCovered
        (fun i hi j hj => neg_le_neg (top j hj i hi))
      intro i hi j hj k hk ij jk
      rw [rightForm hi, rightForm hj, rightForm hk]
      have middle := concave_middle (a := -dir.1) (k := -dir.2) (c := -(dir.2 * 4))
        (neg_neg_of_pos positive) (abscissa_strictMono m ij) (abscissa_strictMono m jk)
      simpa only [projection, upperCurve, mul_add, neg_add_rev, neg_mul, add_assoc,
        add_comm, add_left_comm] using middle
    by_cases intersects : (A ∩ L).Nonempty
    · obtain ⟨i,hi⟩ := intersects
      obtain ⟨hiA,hiL⟩ := Finset.mem_inter.mp hi
      have chooseRight : R ⊆ A := by
        intro j hj
        rcases Finset.mem_union.mp (rightCovered hj) with chosen | rejected
        · exact chosen
        · exact (above i hiL j hj).not_ge (top i hiA j rejected) |>.elim
      have shapeA : A = (A ∩ L) ∪ R := by
        rw [← Finset.inter_eq_right.mpr chooseRight, ← Finset.inter_union_distrib_left,
          ← cover]
        exact (Finset.inter_eq_left.mpr Finset.subset_union_left).symm
      have shapeB : B = L \ (A ∩ L) := by
        ext j
        have all : j ∈ A ∪ B ↔ j ∈ L ∪ R := cover ▸ Iff.rfl
        simp only [Finset.mem_union] at all
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        have rToA : j ∈ R → j ∈ A := fun h => chooseRight h
        have exclusive : ¬(j ∈ A ∧ j ∈ B) :=
          fun h => Finset.disjoint_left.mp hdisjoint h.1 h.2
        tauto
      exact ⟨shapeA ▸ two_of_contiguous_union LA interval_contiguous,
        shapeB ▸ interval_remove_contiguous LA⟩
    · have chooseLeft : L ⊆ B := by
        intro j hj
        rcases Finset.mem_union.mp (leftCovered hj) with chosen | rejected
        · exact (intersects ⟨j, Finset.mem_inter.mpr ⟨chosen, hj⟩⟩).elim
        · exact rejected
      have shapeB : B = L ∪ (B ∩ R) := by
        rw [← Finset.inter_eq_right.mpr chooseLeft, ← Finset.inter_union_distrib_left,
          ← cover]
        exact (Finset.inter_eq_left.mpr Finset.subset_union_right).symm
      have shapeA : A = R \ (B ∩ R) := by
        ext j
        have all : j ∈ A ∪ B ↔ j ∈ L ∪ R := cover ▸ Iff.rfl
        simp only [Finset.mem_union] at all
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        have lToB : j ∈ L → j ∈ B := fun h => chooseLeft h
        have exclusive : ¬(j ∈ A ∧ j ∈ B) :=
          fun h => Finset.disjoint_left.mp hdisjoint h.1 h.2
        tauto
      exact ⟨shapeA ▸ interval_remove_contiguous RB,
        shapeB ▸ two_of_contiguous_union interval_contiguous RB⟩

theorem rank_partition {m : ℕ} (S : RankProfile m) (dir : Plane)
    (hS : BandIntervals S.1) (hdir : dir ≠ (0, 0)) (A : Half S.1)
    (hA : RankOptimal (scoreKey S dir) A) :
    StockPartition S.1 (projectedHalf A) := by
  obtain ⟨a,b,c,d,hb,hc,stocks⟩ := hS
  obtain ⟨disjoint, cover⟩ := projected_partition A
  have top (i) (hi : i ∈ projectedHalf A 0) (j) (hj : j ∈ projectedHalf A 1) :
      projection dir (realPoint j) ≤ projection dir (realPoint i) := by
    rw [projected_zero, Finset.mem_eraseNone] at hi
    rw [projected_one, Finset.mem_eraseNone] at hj
    exact hA _ hi _ hj
  have geometry : HasAtMostIntervals 2 (projectedHalf A 0) ∧
      HasAtMostIntervals 2 (projectedHalf A 1) := by
    rcases le_or_gt 0 dir.2 with positive | negative
    · exact shapes_nonneg_vertical dir hdir positive hb hc (cover.trans stocks) disjoint top
    · let negDir : Plane := (-dir.1,-dir.2)
      have nonzero : negDir ≠ (0,0) := by
        intro equal
        apply hdir
        exact Prod.ext (neg_eq_zero.mp (congrArg Prod.fst equal))
          (neg_eq_zero.mp (congrArg Prod.snd equal))
      have negScore (p : Plane) : projection negDir p = -projection dir p := by
        unfold projection negDir
        ring
      have revTop (i) (hi : i ∈ projectedHalf A 1) (j) (hj : j ∈ projectedHalf A 0) :
          projection negDir (realPoint j) ≤ projection negDir (realPoint i) := by
        rw [negScore, negScore]
        exact neg_le_neg (top j hj i hi)
      have revCover : projectedHalf A 1 ∪ projectedHalf A 0 = S.1 := by
        rwa [Finset.union_comm]
      exact (shapes_nonneg_vertical negDir nonzero (neg_nonneg.mpr negative.le) hb hc
        (revCover.trans stocks) disjoint.symm revTop).symm
  refine ⟨disjoint, cover, fun s => ⟨projected_balanced A s, ?_⟩⟩
  fin_cases s
  · exact geometry.1
  · exact geometry.2


end FairDivision.Finite.ProjectionRanking.IntervalPartition
