import EF1FPO.StronglyPolynomial.ThresholdEvents

/-! A concrete strict row depends on the probe only through the answers to
its positive cutoff roots. -/

set_option autoImplicit false
namespace EF1FPO.ThresholdEvents

open V5CutoffRAM

theorem map_pointwise {α β : Type*} {f g : α → β} {l : List α}
    (eq : l.map f = l.map g) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.cons.injEq] at eq
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact eq.1
    · exact ih eq.2 _ h

theorem strict_result {s goods : ℕ} (m t : Mem) (q q' rho : ℚ) (total : ℕ → ℚ)
    (positive : 0 < rho) (left : 0 < q) (right : 0 < q')
    (size : m.index 50 = goods ∧ t.index 50 = goods)
    (scale : m.data 50 = rho*q ∧ t.data 50 = rho*q')
    (clips : ReadKey m 52 54 = ReadKey t 52 54 ∧ ReadKey m 56 58 = ReadKey t 56 58)
    (keys : ∀ j < goods, key s m j = key s t j)
    (totals : ∀ j < goods,
      V5CutoffRAM.total s m (key s m j) goods = total j ∧ V5CutoffRAM.total s t (key s t j) goods = total j)
    (answers : (roots rho total goods).map (fun r => decide (r < q)) =
      (roots rho total goods).map (fun r => decide (r < q'))) :
    result s true m = result s true t := by
  have tests (j : ℕ) (hj : j<goods) :
      accepts true m (V5CutoffRAM.total s m (key s m j) (m.index 50)) ↔
      accepts true t (V5CutoffRAM.total s t (key s t j) (t.index 50)) := by
    rw [size.1,size.2,(totals j hj).1,(totals j hj).2]
    simp only [accepts,ite_true,score,power,pow_one,scale.1,scale.2]
    by_cases h : 0 < total j
    · let r := V5Parametric.positiveSumRoot rho (total j)
      have member : r ∈ roots rho total goods := by
        apply List.mem_filterMap.mpr
        exact ⟨j,List.mem_range.mpr hj,by simp [h,r]⟩
      have verdict := map_pointwise answers r member
      have equivalent : (r < q) ↔ (r < q') := decide_eq_decide.mp verdict
      have a := V5Parametric.strictPositiveSum rho (total j) q positive h
      have b := V5Parametric.strictPositiveSum rho (total j) q' positive h
      exact a.2.symm.trans (equivalent.trans b.2)
    · have h₁ : rho*q*total j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos positive left).le (not_lt.mp h)
      have h₂ : rho*q'*total j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos positive right).le (not_lt.mp h)
      exact iff_of_false (by intro h; linarith) (by intro h; linarith)
  have trace (j : ℕ) (hj : j≤goods) : best s true m j = best s true t j := by
    induction j with
    | zero => exact clips.2
    | succ j ih =>
      have hj' : j<goods := Nat.lt_of_succ_le hj
      have th := tests j hj'
      by_cases h : accepts true m (V5CutoffRAM.total s m (key s m j) (m.index 50))
      · have ht := th.mp h
        simp only [best,ite_eq_left h,ite_eq_left ht]
        rw [ih hj'.le,keys j hj']
      · have ht : ¬ accepts true t (V5CutoffRAM.total s t (key s t j) (t.index 50)) := fun e => h (th.mpr e)
        simp only [best,ite_eq_right h,ite_eq_right ht,ih hj'.le]
  unfold result
  rw [clips.1,clips.2,size.1,size.2,trace goods le_rfl]

end EF1FPO.ThresholdEvents
