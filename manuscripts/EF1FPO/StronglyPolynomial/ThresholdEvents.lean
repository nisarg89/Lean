import EF1FPO.StronglyPolynomial.CutoffRAM

/-! Root values of strict comparisons are determined by the matching row's
weights and visited levels. -/
set_option autoImplicit false
namespace EF1FPO.ThresholdEvents
open V5CutoffRAM (Mem)
open V5RamSize (Height)

def roots (rho : ℚ) (total : ℕ → ℚ) (goods : ℕ) : List ℚ :=
  (List.range goods).filterMap fun j =>
    if 0 < total j then some (V5Parametric.positiveSumRoot rho (total j)) else none

theorem history (stride : ℕ) (m : Mem) (q rho : ℚ) (totals : ℕ → ℚ) (goods : ℕ)
    (hq : 0 < q) (hrho : 0 < rho) (scale : m.data 50 = rho*q)
    (total : ∀ j < goods,
      V5CutoffRAM.total stride m (V5CutoffRAM.key stride m j) (m.index 50) = totals j) :
    V5CutoffRAM.Trace.history stride m q goods = roots rho totals goods := by
  unfold V5CutoffRAM.Trace.history roots
  apply List.filterMap_congr
  intro j hj
  have hp := total j (List.mem_range.mp hj)
  have e : V5CutoffRAM.Trace.totalScore stride m j = rho*q*totals j := by
    simp [V5CutoffRAM.Trace.totalScore,V5CutoffRAM.score,V5CutoffRAM.power,scale,hp]
  by_cases h : 0 < totals j
  · simp [e,(V5StrictRecorder.strict_root q rho (totals j) hq hrho h).1, mul_pos (mul_pos hrho hq) h,h]
  · simp [e,h,not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (mul_pos hrho hq).le (le_of_not_gt h))]

theorem root_width (rho : ℚ) (total : ℕ → ℚ) (goods B : ℕ)
    (pos : 0 < rho) (hR : Height B rho) (hT : ∀ j < goods, Height B (total j)) :
    ∀ r ∈ roots rho total goods, 0 < r ∧ Height (B+B) r := by
  intro r hr
  obtain ⟨j,hj,he⟩ := List.mem_filterMap.mp hr
  by_cases t : 0 < total j
  · have eq : V5Parametric.positiveSumRoot rho (total j) = r := by simpa [t] using he
    rw [← eq]
    exact ⟨inv_pos.mpr (mul_pos pos t), (hR.mul (hT j (List.mem_range.mp hj))).inv⟩
  · simp [t] at he

end EF1FPO.ThresholdEvents
