import RandomizedProportionalCake.Lower.ConnectedGeometry
import RandomizedProportionalCake.Lower.Information

/-! Hidden-order recovery for connected proportional outputs with arbitrary endpoints. -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.HiddenOrder

open FairDivision.Cake

open FairDivision.Cake.ConnectedGeometry FairDivision.Cake.UniformInterval

open Set MeasureTheory Geometry HardMeasures ConnectedGeometry
open scoped BigOperators

variable {n : ℕ}

private theorem internal_guard (A : OrderedPartition n) (hA : A.InGuards) (i : Block n)
    (h₀ : 0 < i.val) (h₁ : i.val < n) : A.boundary i ∈ Ioo (guardLeft i) (guardRight i) := by
  let j : Fin n := ⟨i.val - 1, by omega⟩
  have he : j.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
  simpa only [he] using hA j (show i.val - 1 + 1 < n by omega)

private theorem left_in_guard (A : OrderedPartition n) (hA : A.InGuards)
    (j : Fin n) : A.boundary j.castSucc ∈ guard j.castSucc := by
  by_cases hj : j.val = 0
  · have he : j.castSucc = 0 := Fin.ext (by simpa using hj)
    have hg : guardLeft (0 : Block n) = 0 := by simp [guardLeft]
    rw [he, A.first]
    change (0 : Point) ∈ Icc (guardLeft (0 : Block n)) (guardRight (0 : Block n))
    rw [hg]
    exact ⟨le_rfl, bot_le⟩
  · exact Ioo_subset_Icc_self (internal_guard A hA _ (Nat.pos_of_ne_zero hj) j.isLt)

private theorem right_guard_left_le (A : OrderedPartition n) (hA : A.InGuards) (j : Fin n) :
    guardLeft j.succ ≤ A.boundary j.succ := by
  by_cases hj : j.val + 1 < n
  · exact (hA j hj).1.le
  · have he : j.succ = Fin.last n := Fin.ext (by simp; omega)
    rw [he, A.last]
    exact le_top

private def leftPart (A : OrderedPartition n) (j : Fin n) : Set Point :=
  Icc (A.boundary j.castSucc) (A.boundary j.succ) ∩ guard j.castSucc

private def rightPart (A : OrderedPartition n) (j : Fin n) : Set Point :=
  Icc (A.boundary j.castSucc) (A.boundary j.succ) ∩ guard j.succ

private theorem eval_adjacent (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n)
    (A : OrderedPartition n) (hA : A.InGuards) (j : Fin n) :
    (profile hn kind T p).eval (A.boundary j.castSucc) (A.boundary j.succ) =
      (profile hn kind T p).measure.real (leftPart A j) +
      (profile hn kind T p).measure.real (rightPart A j) := by
  let μ := (profile hn kind T p).measure
  let U := ⋃ k : Block n, guard k
  have hnul : μ.real Uᶜ = 0 := (measureReal_eq_zero_iff (μ := μ)).mpr
    (measureFor_blockMass_support hn kind T p).2
  have hcover : Icc (A.boundary j.castSucc) (A.boundary j.succ) ⊆
      (leftPart A j ∪ rightPart A j) ∪ Uᶜ := by
    intro x hx
    by_cases hU : x ∈ U
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hU
      by_cases hel : k = j.castSucc
      · exact Or.inl (Or.inl ⟨hx, hel ▸ hk⟩)
      by_cases her : k = j.succ
      · exact Or.inl (Or.inr ⟨hx, her ▸ hk⟩)
      rcases lt_or_gt_of_ne hel with h | h
      · exact False.elim (not_lt_of_ge (((left_in_guard A hA j).1.trans hx.1).trans hk.2)
          (guard_separate hn h))
      · have h' : j.succ < k := lt_of_le_of_ne h (Ne.symm her)
        have hj : j.val + 1 < n := by have := k.isLt; change j.val + 1 < k.val at h'; omega
        exact False.elim (not_lt_of_ge (hk.1.trans (hx.2.trans (hA j hj).2.le))
          (guard_separate hn h'))
    · exact Or.inr hU
  have hd : Disjoint (leftPart A j) (rightPart A j) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact (not_lt_of_ge (hy.2.1.trans hx.2.2)) (guard_adjacent hn j)
  have hu : μ.real (leftPart A j ∪ rightPart A j) =
      μ.real (leftPart A j) + μ.real (rightPart A j) :=
    measureReal_union hd (measurableSet_Icc.inter measurableSet_Icc)
  change μ.real (Icc _ _) = _
  rw [← hu]
  have hlow : μ.real (leftPart A j ∪ rightPart A j) ≤
      μ.real (Icc (A.boundary j.castSucc) (A.boundary j.succ)) :=
    measureReal_mono (union_subset inter_subset_left inter_subset_left)
  refine le_antisymm ?_ hlow
  exact (measureReal_mono hcover).trans (by
    simpa only [hnul, add_zero] using (measureReal_union_le (μ := μ) _ Uᶜ))

private theorem goods_both_positive (hn : 2 ≤ n) (T : Table n) (p : Agent n)
    (A : OrderedPartition n) (hA : A.InGuards) (j : Fin n)
    (hp : 1 / (n : ℝ) ≤ (profile hn .cake T p).eval (A.boundary j.castSucc) (A.boundary j.succ)) :
    0 < (profile hn .cake T p).measure.real (leftPart A j) ∧
    0 < (profile hn .cake T p).measure.real (rightPart A j) := by
  let μ := (profile hn .cake T p).measure
  have hl := measureReal_mono (μ := μ) (inter_subset_right : leftPart A j ⊆ guard j.castSucc)
  have hr := measureReal_mono (μ := μ) (inter_subset_right : rightPart A j ⊆ guard j.succ)
  have hg (k : Block n) : μ.real (guard k) = goodsMass n :=
    (measureFor_blockMass_support hn .cake T p).1 k
  change μ.real (leftPart A j) ≤ μ.real (guard j.castSucc) at hl
  change μ.real (rightPart A j) ≤ μ.real (guard j.succ) at hr
  rw [hg] at hl hr
  rw [eval_adjacent hn .cake T p A hA j] at hp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlt : goodsMass n < 1 / (n : ℝ) := one_div_lt_one_div_of_lt hn' (lt_add_one _)
  change 0 < μ.real (leftPart A j) ∧ 0 < μ.real (rightPart A j)
  change 1 / (n : ℝ) ≤ μ.real (leftPart A j) + μ.real (rightPart A j) at hp
  constructor <;> linarith

private theorem goods_right_past_bump_left (hn : 2 ≤ n) (T : Table n) (p : Agent n)
    (A : OrderedPartition n) (j : Fin n)
    (hp : 0 < (profile hn .cake T p).measure.real (rightPart A j)) :
    bumpLeft j (T j p) < A.boundary j.succ := by
  by_contra! h
  let μ := (profile hn .cake T p).measure
  let B := Icc (bumpLeft j (T j p)) (bumpRight j (T j p))
  have hsub : rightPart A j ⊆ (guard j.succ \ B) ∪ {bumpLeft j (T j p)} := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inr (le_antisymm (hx.1.2.trans h) hxB.1)
    · exact Or.inl ⟨hx.2, hxB⟩
  have hnull : μ (guard j.succ \ B) = 0 := goods_support_in_column hn T p j
  have hz := measure_mono_null hsub
    (measure_union_null hnull (measure_singleton (μ := μ) (bumpLeft j (T j p))))
  exact hp.ne' (by change (μ (rightPart A j)).toReal = 0; simp [hz])

private theorem goods_left_before_bump_right (hn : 2 ≤ n) (T : Table n) (p : Agent n)
    (A : OrderedPartition n) (i j : Fin n) (hij : i.succ = j.castSucc)
    (hp : 0 < (profile hn .cake T p).measure.real (leftPart A j)) :
    A.boundary j.castSucc < bumpRight i (T i p) := by
  by_contra! h
  let μ := (profile hn .cake T p).measure
  let B := Icc (bumpLeft i (T i p)) (bumpRight i (T i p))
  have hsub : leftPart A j ⊆ (guard i.succ \ B) ∪ {bumpRight i (T i p)} := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inr (le_antisymm hxB.2 (h.trans hx.1.1))
    · exact Or.inl ⟨hij ▸ hx.2, hxB⟩
  have hnull : μ (guard i.succ \ B) = 0 := goods_support_in_column hn T p i
  have hz := measure_mono_null hsub
    (measure_union_null hnull (measure_singleton (μ := μ) (bumpRight i (T i p))))
  exact hp.ne' (by change (μ (leftPart A j)).toReal = 0; simp [hz])

private theorem rank_le_of_pos (hn : 2 ≤ n) (input : Information.HardInput n)
    (A : OrderedPartition n) (hA : A.InGuards)
    (hp : ∀ j : Fin n, 1 / (n : ℝ) ≤ (profile hn .cake input.2.val (A.order j)).eval
      (A.boundary j.castSucc) (A.boundary j.succ)) : ∀ j : Fin n, j ≤ input.1 (A.order j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  intro j
  induction j using Fin.induction with
  | zero => exact bot_le
  | succ i ih =>
    by_contra! h
    let j := i.succ
    let k := i.castSucc
    let p := A.order k
    let q := A.order j
    have he : k.succ = j.castSucc := Fin.ext rfl
    have hp' : k ≤ input.1 p := ih
    have hq' : input.1 q ≤ k := Nat.le_of_lt_succ h
    have hne : input.1 q ≠ input.1 p :=
      fun e => (Fin.castSucc_lt_succ (i := i)).ne
        (A.order.injective (input.1.injective e.symm))
    have hs : input.2.val k q < input.2.val k p := by
      rcases lt_or_eq_of_le hq' with hq | hq
      · have hl := compare_lt_iff_lt.mp ((input.2.property k q).trans (compare_lt_iff_lt.mpr hq))
        have hr : k ≤ input.2.val k p := by
          by_contra! hb
          exact hp'.not_gt (compare_lt_iff_lt.mp ((input.2.property k p).symm.trans
            (compare_lt_iff_lt.mpr hb)))
        exact hl.trans_le hr
      · have hl := compare_eq_iff_eq.mp ((input.2.property k q).trans (compare_eq_iff_eq.mpr hq))
        have hr : k < input.1 p := hp'.lt_of_ne (fun e => hne (hq.trans e))
        have hr' := compare_gt_iff_gt.mp ((input.2.property k p).trans (compare_gt_iff_gt.mpr hr))
        exact hl.trans_lt hr'
    have horder : bumpRight k (input.2.val k q) ≤ bumpLeft k (input.2.val k p) :=
      Set.monotone_projIcc zero_le_one (rawBump_order hn k hs)
    have hprev := goods_right_past_bump_left hn input.2.val p A k
      (goods_both_positive hn input.2.val p A hA k (hp k)).2
    have hnext := goods_left_before_bump_right hn input.2.val q A k j he
      (goods_both_positive hn input.2.val q A hA j (hp j)).1
    exact (not_lt_of_ge horder) (hprev.trans (he ▸ hnext))

/-- The sorted goods owners are the inverse of the hidden agent-to-rank map. -/
theorem goods_order_of_piece_evals (hn : 2 ≤ n) (input : Information.HardInput n)
    (A : OrderedPartition n) (hA : A.InGuards)
    (hp : ∀ j : Fin n, 1 / (n : ℝ) ≤ (profile hn .cake input.2.val (A.order j)).eval
      (A.boundary j.castSucc) (A.boundary j.succ)) : A.order = input.1.symm := by
  classical
  let σ := A.order.trans input.1
  have hle : ∀ j : Fin n, j.val ≤ (σ j).val := rank_le_of_pos hn input A hA hp
  have hsum : (∑ j : Fin n, (σ j).val) = ∑ j : Fin n, j.val := σ.sum_comp Fin.val
  apply Equiv.ext
  intro j
  apply input.1.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  by_contra! h
  have hlt := lt_of_le_of_ne (hle j) (Ne.symm h)
  have hs := Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ _, hlt⟩
  exact hs.not_ge hsum.le

theorem hardGoods_order_eq_hidden (hn : 2 ≤ n) (input : Information.HardInput n)
    (A : OrderedPartition n) (hA : A.InGuards)
    (hp : A.toDivision.Proportional .cake (profile hn .cake input.2.val)) :
    A.order = input.1.symm := by
  apply goods_order_of_piece_evals hn input A hA
  intro j
  have hj := hp (A.order j)
  change (profile hn .cake input.2.val (A.order j)).total / (n : ℝ) ≤ _ at hj
  rwa [totals hn, A.piece_eval _ A.toDivision_correct.2.2] at hj

theorem hardGoods_division_order (hn : 2 ≤ n) (input : Information.HardInput n)
    (D : Division n) (hc : D.Complete) (hi : D.Connected)
    (hp : D.Proportional .cake (profile hn .cake input.2.val)) :
    (orderedPartition D hc hi (goods_positiveCount hn input.2.val D hp)).order =
      input.1.symm := by
  let h := goods_positiveCount hn input.2.val D hp
  let A := orderedPartition D hc hi h
  apply goods_order_of_piece_evals hn input A (goods_orderedPartition_inGuards hn _ _ hc hi hp)
  intro j
  have hj := hp (A.order j)
  change (profile hn .cake input.2.val (A.order j)).total / (n : ℝ) ≤ _ at hj
  rwa [totals hn, A.piece_eval D (orderedPartition_represents D hc hi h)] at hj

end RandomizedProportionalCake.HiddenOrder
