import Algorithms.SC.UnitNetwork

/-! Clear a rational unit network's denominators by one product. -/
noncomputable section
namespace SantaClaus
variable {V E : Type*} [Fintype E] [DecidableEq E]

def arcDen (x : E → ℚ) : ℤ := ∏ e, ((x e).den : ℤ)

def arcNum (x : E → ℚ) (e : E) : ℤ :=
  (∏ f ∈ Finset.univ.erase e, ((x f).den : ℤ)) * (x e).num

omit [DecidableEq E] in
theorem arcDen_pos (x : E → ℚ) : 0 < arcDen x := by
  exact Finset.prod_pos fun e _ => by exact_mod_cast (x e).den_pos

theorem arcNum_eq (x : E → ℚ) (e : E) :
    (arcNum x e : ℚ) = (arcDen x : ℚ) * x e := by
  have hd : (0 : ℚ) < (x e).den := by exact_mod_cast (x e).den_pos
  have hn := (div_eq_iff hd.ne').mp (Rat.num_div_den (x e))
  unfold arcNum arcDen
  rw [← Finset.mul_prod_erase Finset.univ (fun f => ((x f).den : ℤ)) (Finset.mem_univ e)]
  push_cast
  rw [hn]
  ring

variable [DecidableEq V] (N : UnitNetwork V E)

def UnitNetwork.netRat (x : E → ℚ) (v : V) : ℚ :=
  ∑ e, x e * (N.arrival v e : ℚ)

theorem UnitNetwork.clear_denominators (x : E → ℚ) (b : V → ℤ)
    (h : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hb : ∀ v, N.netRat x v = b v) :
    N.feasible (arcDen x) b (arcNum x) := by
  have hp := arcDen_pos x
  have hg : (0 : ℚ) < arcDen x := by exact_mod_cast hp
  refine ⟨hp, fun e => ?_, fun v => ?_⟩
  · have hl : 0 ≤ (arcNum x e : ℚ) := by rw [arcNum_eq]; exact mul_nonneg hg.le (h e).1
    have hr : (arcNum x e : ℚ) ≤ arcDen x := by
      rw [arcNum_eq]
      exact mul_le_of_le_one_right hg.le (h e).2
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  · suffices ((N.net (arcNum x) v : ℤ) : ℚ) = ((arcDen x * b v : ℤ) : ℚ) by
      exact_mod_cast this
    unfold net
    push_cast
    rw [← hb, netRat, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [arcNum_eq, mul_assoc]

end SantaClaus
