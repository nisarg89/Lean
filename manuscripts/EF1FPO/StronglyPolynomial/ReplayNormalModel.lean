import EF1FPO.StronglyPolynomial.ReplayNormalRAM
import EF1FPO.StronglyPolynomial.SignSearch
import EF1FPO.StronglyPolynomial.SignProductRAM

open scoped BigOperators
open EF1FPO.V5ReplayNormalRAM
namespace EF1FPO.V5ReplayNormalRAM.ModelCheck

open EF1FPO.V5SignSearch

def tag (z : Ordering) : ℤ := match z with | .lt => -1 | .eq => 0 | .gt => 1

theorem tag_cast (z : Ordering) : (tag z : ℚ) = EF1FPO.V5SignProductRAM.code z := by cases z <;> rfl

theorem top_eq_highest {D : ℕ} (v : Fin D → ℤ) : top (List.ofFn v) = highest v := by
  induction D with
  | zero => simp [List.ofFn_zero,top,highest]
  | succ D ih =>
    rw [List.ofFn_succ',List.concat_eq_append,top,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change remember (top (List.ofFn (v ∘ Fin.castSucc))) (v (Fin.last D)) = _
    rw [ih]
    rfl

private theorem sum_counts {D : ℕ} (xs : List (Fin D)) : (∑ i, xs.count i) = xs.length := by
  rw [← List.sum_toFinset_count_eq_length xs]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  exact List.count_eq_zero_of_not_mem (by simpa using hi)

theorem difference_bounded {D M : ℕ} (xs ys : List (Fin D)) (hM : xs.length+ys.length ≤ M) :
    Bounded M (difference xs ys) := by
  unfold Bounded
  calc
    _ ≤ ∑ i : Fin D, (xs.count i + ys.count i) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [difference,sub_eq_add_neg] using Int.natAbs_add_le (xs.count i : ℤ) (-(ys.count i : ℤ))
    _ = xs.length+ys.length := by rw [Finset.sum_add_distrib,sum_counts,sum_counts]
    _ ≤ M := hM

private theorem sign_eq_neg {D M : ℕ} (r : Fin D → ℚ) (hr : ∀ i, 0<r i) (v : Fin D→ℤ)
    (hv : Bounded M v) (h : sign r v = .eq) : sign r (-v) = .eq := by
  have hn : Bounded M (-v) := by simpa [Bounded] using hv
  obtain ⟨ε,hε,hε'⟩ := ((eventual_sign r hr v hv).and (eventual_sign r hr (-v) hn)).exists
  have hq : dot v (perturb M r ε) = 0 := (compare_eq_iff_eq.mp (hε.symm.trans h)).symm
  have hnq : dot (-v) (perturb M r ε) = -dot v (perturb M r ε) := by
    simp [dot, Finset.sum_neg_distrib]
  have hzero : compare (0 : ℝ) 0 = .eq := compare_eq_iff_eq.mpr rfl
  simpa only [hnq,hq,neg_zero,hzero] using hε'

theorem failed_orientation {D M : ℕ} (r q : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (xs ys : List (Fin D)) (hM : xs.length+ys.length ≤ M) (cut : Fin D → ℤ)
    (hc : comparisonCut r q (difference xs ys) = some cut) :
    let ε := tag (sign r (difference xs ys))
    (ε=1 ∨ ε = -1) ∧ (∀ i, ε*difference xs ys i = -(cut i)) ∧ (-cut : Fin D → ℤ) ≠ 0 := by
  let v := difference xs ys
  have hv := difference_bounded xs ys hM
  have hf := comparisonCut_sound r q hr v cut hv hc
  have hnonzero : (-cut : Fin D→ℤ) ≠ 0 := by
    intro hz
    have he : cut = 0 := neg_eq_zero.mp hz
    have hs := hf.2.1
    simp [he] at hs
  have heq : sign r v ≠ .eq := by
    intro hz
    have hn := sign_eq_neg r hr v hv hz
    have he : -v = cut := by
      unfold comparisonCut at hc
      split at hc
      · contradiction
      · simpa [v,hz] using hc
    have hh := hf.2.1
    rw [← he,hn] at hh
    contradiction
  have hrow : cut = if sign r v = .lt then v else -v := by
    unfold comparisonCut at hc
    split at hc
    · contradiction
    · simpa [v] using (Option.some.inj hc).symm
  change (tag (sign r v)=1 ∨ tag (sign r v) = -1) ∧ _
  cases hs : sign r v with
  | eq => exact (heq hs).elim
  | lt => exact ⟨Or.inr rfl,fun i => by simp [hrow,hs,tag,v],hnonzero⟩
  | gt => exact ⟨Or.inl rfl,fun i => by simp [hrow,hs,tag,v],hnonzero⟩


end EF1FPO.V5ReplayNormalRAM.ModelCheck
