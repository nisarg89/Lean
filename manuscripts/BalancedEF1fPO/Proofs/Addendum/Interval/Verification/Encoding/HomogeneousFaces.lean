import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedLPFaceGrid
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalSignFeasibility

/-! Signed homogeneous comparisons can be sampled in the unit box, including the signs of unanchored potentials. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.HomogeneousFaces
open BoxedOmittedEquations BoxedOmittedLP

def evalRow {r c : ℕ} (A : Fin r → Fin c → ℚ) (x : Fin c → ℚ) (i : Fin r) :=
  ∑ j, A i j*x j

def marginRow {r c : ℕ} (A : Fin r → Fin c → ℚ) (i : Fin (r+r)) (s : Ordering) : Fin (c+1) → ℚ :=
  match finSumFinEquiv.symm i with
  | .inl k => Fin.cases (if s = .eq then 0 else -1) (fun j => if s = .lt then -A k j else A k j)
  | .inr k => Fin.cases 0 (fun j => if s = .eq then -A k j else 0)

def duplicated {r : ℕ} (s : Fin r → Ordering) (i : Fin (r+r)) := Sum.elim s s (finSumFinEquiv.symm i)

theorem boxed_margin_iff {r c : ℕ} (A : Fin r → Fin c → ℚ) (s : Fin r → Ordering)
    (x : Fin c → ℚ) (epsilon : ℚ) :
    BoxedWeakFeasible (fun i => marginRow A i (duplicated s i)) (fun _ => 0)
      (fun _ => -1) (fun _ => 1) (Fin.cases epsilon x) ↔
      (-1 ≤ epsilon ∧ epsilon ≤ 1) ∧ (∀ j, |x j|≤1) ∧ ∀ i,
        match s i with
        | .lt => evalRow A x i ≤ -epsilon
        | .eq => evalRow A x i = 0
        | .gt => epsilon ≤ evalRow A x i := by
  let z : Fin (c+1) → ℚ := Fin.cases epsilon x
  have left (i : Fin r) :
      (∑ j, marginRow A (finSumFinEquiv (Sum.inl i)) (duplicated s (finSumFinEquiv (Sum.inl i))) j*z j) =
      match s i with
      | .lt => -epsilon-evalRow A x i
      | .eq => evalRow A x i
      | .gt => -epsilon+evalRow A x i := by
    simp only [marginRow,duplicated,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    rw [Fin.sum_univ_succ]
    cases h : s i <;> simp [h,z,evalRow,neg_mul,Finset.sum_neg_distrib] <;> ring
  have right (i : Fin r) :
      (∑ j, marginRow A (finSumFinEquiv (Sum.inr i)) (duplicated s (finSumFinEquiv (Sum.inr i))) j*z j) =
        (if s i=.eq then -evalRow A x i else 0) := by
    simp only [marginRow,duplicated,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    rw [Fin.sum_univ_succ]
    cases h : s i <;> simp [h,z,evalRow,neg_mul,Finset.sum_neg_distrib]
  constructor
  · rintro ⟨hw,hbox⟩
    refine ⟨hbox 0,fun j => abs_le.mpr (hbox j.succ),?_⟩
    intro i
    have hl := hw (finSumFinEquiv (Sum.inl i))
    have hr := hw (finSumFinEquiv (Sum.inr i))
    change 0≤∑ j, _*z j at hl hr
    rw [left] at hl
    rw [right] at hr
    cases hs : s i <;> simp only [hs,reduceCtorEq,ite_false,ite_true] at hl hr ⊢ <;> linarith
  · rintro ⟨he,hx,hw⟩
    refine ⟨?_,Fin.cases he (fun j => abs_le.mp (hx j))⟩
    intro k
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective k
    rcases i with i | i
    · change 0≤∑ j, _*z j
      rw [left]
      have hh := hw i
      cases hs : s i <;> simp only [hs] at hh ⊢ <;> linarith
    · change 0≤∑ j, _*z j
      rw [right]
      have hh := hw i
      cases hs : s i <;> simp only [hs,reduceCtorEq,ite_false,ite_true] at hh ⊢ <;> linarith

private theorem boxed_of_rational {r c : ℕ} (A : Fin r → Fin c → ℚ) (s : Fin r → Ordering)
    (y : Fin c → ℚ) (hy : ∀ i, HoldsSign (s i) ((evalRow A y i:ℚ):ℝ)) :
    ∃ y : Fin (c+1) → ℚ, 0 < y 0 ∧ BoxedWeakFeasible (fun i => marginRow A i (duplicated s i))
      (fun _ => 0) (fun _ => -1) (fun _ => 1) y := by
  classical
  let B := 1+∑ j, |y j|
  have hB : 0<B := by dsimp [B]; positivity
  let u := fun j => y j/B
  have hscale (i) : evalRow A u i = evalRow A y i / B := by
    simp only [evalRow,u,mul_div_assoc,Finset.sum_div]
  have box (j) : |u j| ≤ 1 := by
    rw [show |u j| = |y j|/B by simp [u,abs_div,abs_of_pos hB]]
    apply (div_le_one hB).mpr
    have h := Finset.single_le_sum (s := Finset.univ) (fun j _ => abs_nonneg (y j)) (Finset.mem_univ j)
    dsimp [B]; linarith
  let width (i : Fin r) : ℚ := if evalRow A u i = 0 then 1 else |evalRow A u i|
  have wp i : 0 < width i := by dsimp [width]; split_ifs with hz; norm_num; exact abs_pos.mpr hz
  let T := insert (1:ℚ) (Finset.univ.image width)
  have ht : T.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let e := T.min' ht
  have he : 0 < e := by
    have hh := Finset.min'_mem T ht
    rcases Finset.mem_insert.mp hh with h | h
    · change 0 < T.min' ht; rw [h]; norm_num
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact (wp i).trans_eq hi
  have hsmall (i) : e ≤ width i := Finset.min'_le T _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem width (Finset.mem_univ i)))
  have he1 : e ≤ 1 := Finset.min'_le T 1 (Finset.mem_insert_self _ _)
  let z : Fin (c+1) → ℚ := Fin.cases e u
  refine ⟨z,by change 0 < e; exact he,(boxed_margin_iff A s u e).2 ⟨⟨by linarith only [he],he1⟩,box,?_⟩⟩
  intro i
  have hv := hy i
  change HoldsSign (s i) ((evalRow A y i:ℚ):ℝ) at hv
  have small := hsmall i
  cases hs : s i with
  | lt =>
    change evalRow A u i ≤ -e
    have hl : evalRow A y i < 0 := by exact_mod_cast (show ((evalRow A y i:ℚ):ℝ) < 0 by simpa [hs,HoldsSign] using hv)
    have hu : evalRow A u i < 0 := by rw [hscale]; exact div_neg_of_neg_of_pos hl hB
    simpa [width,hu.ne,abs_of_neg hu] using neg_le_neg small
  | eq =>
    change evalRow A u i = 0
    have hl : evalRow A y i = 0 := by exact_mod_cast (show ((evalRow A y i:ℚ):ℝ) = 0 by simpa [hs,HoldsSign] using hv)
    rw [hscale,hl,zero_div]
  | gt =>
    change e ≤ evalRow A u i
    have hl : 0 < evalRow A y i := by exact_mod_cast (show 0 < ((evalRow A y i:ℚ):ℝ) by simpa [hs,HoldsSign] using hv)
    have hu : 0 < evalRow A u i := by rw [hscale]; exact div_pos hl hB
    simpa [width,hu.ne',abs_of_pos hu] using small

set_option maxHeartbeats 900000 in
theorem positive_boxed_representative {r c : ℕ} (A : Fin r → Fin c → ℚ) (x : Fin c → ℝ) :
    let s (i : Fin r) := compare (∑ j, (A i j:ℝ)*x j) 0
    ∃ y : Fin (c+1) → ℚ, 0 < y 0 ∧ BoxedWeakFeasible (fun i => marginRow A i (duplicated s i))
      (fun _ => 0) (fun _ => -1) (fun _ => 1) y := by
  classical
  let s := fun i => compare (∑ j, (A i j:ℝ)*x j) 0
  obtain ⟨y,hy⟩ := exists_rational_realizing_sign_pattern A s x (fun i => holdsSign_compare _)
  exact boxed_of_rational A s y hy

theorem signs_of_margin {r c : ℕ} (A : Fin r → Fin c → ℚ) (s : Fin r → Ordering) (y : Fin (c+1) → ℚ)
    (fy : BoxedWeakFeasible (fun i => marginRow A i (duplicated s i)) (fun _ => 0) (fun _ => -1) (fun _ => 1) y)
    (hp : 0 < y 0) : ∀ i, compare (evalRow A (fun j => y j.succ) i) 0 = s i := by
  have e : (Fin.cases (y 0) (fun j => y j.succ) : Fin (c+1) → ℚ) = y := by
    funext j; exact Fin.cases rfl (fun _ => rfl) j
  have h := (boxed_margin_iff A s (fun j => y j.succ) (y 0)).1 (by rw [e]; exact fy)
  intro i
  have hrow := h.2.2 i
  cases hs : s i with
  | lt =>
    apply compare_lt_iff_lt.mpr
    simp only [hs] at hrow
    linarith
  | eq =>
    apply compare_eq_iff_eq.mpr
    simpa [hs] using hrow
  | gt =>
    apply compare_gt_iff_gt.mpr
    exact hp.trans_le (by simpa [hs] using hrow)

theorem list_covers {r c : ℕ} (A : Fin r → Fin c → ℚ) (x : Fin c → ℝ) :
    ∃ y ∈ BoxedLPFaceGrid.points (marginRow A) (fun _ => 0) (fun _ => -1) (fun _ => 1),
      ∀ i, compare (evalRow A (fun j => y j.succ) i) 0 = compare (∑ j,(A i j:ℝ)*x j) 0  := by
  let s (i : Fin r) := compare (∑ j,(A i j:ℝ)*x j) 0
  obtain ⟨u,hu,fu⟩ := positive_boxed_representative A x
  obtain ⟨y,hm,yr,yb,ym⟩ := BoxedLPFaceGrid.covers (marginRow A) (duplicated s)
    (fun _ => 0) (fun _ => -1) (fun _ => 1) 0 u fu.1 fu.2
  exact ⟨y,hm,signs_of_margin A s y ⟨yr,yb⟩ (hu.trans_le ym)⟩

/-- A tuple of c+1 concrete affine LP rows suffices for each original real sign pattern. -/
theorem hits {r c : ℕ} (A : Fin r → Fin c → ℚ) (x : Fin c → ℝ) :
    ∃ (keys : Fin (c+1) → Column (r+r) (c+1)) (labels : Fin (c+1) → Ordering) (y : Fin (c+1) → ℚ),
      reply (fun k => line (marginRow A) (fun _ => 0) (fun _ => -1) (fun _ => 1) (keys k) (labels k))
        (fun _ => -1) = some y ∧
      ∀ i, compare (evalRow A (fun j => y j.succ) i) 0 = compare (∑ j,(A i j:ℝ)*x j) 0  := by
  let s (i : Fin r) := compare (∑ j,(A i j:ℝ)*x j) 0
  obtain ⟨u,hu,fu⟩ := positive_boxed_representative A x
  obtain ⟨keys,os,y,hret,fy,hmax⟩ := BoxedOmittedLP.hits (marginRow A) (duplicated s)
    (fun _ => 0) (fun _ => -1) (fun _ => 1) 0 u fu
  exact ⟨keys,os,y,hret,signs_of_margin A s y fy (hu.trans_le hmax)⟩

end FairDivision.FE.MixedManna.Interval.HomogeneousFaces
