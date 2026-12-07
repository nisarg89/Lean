import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ParetoVerifier

/-! A strict Pareto improvement scaled to gain at least one; no coefficient contains a sum of valuations. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.ParetoImprovement

abbrev Table (n m : ℕ) := Fin n → Fin m → ℝ
def gain {n m : ℕ} (v a y : Table n m) (t : ℝ) (i : Fin n) :=
  fractionalValue v y i-t*fractionalValue v a i

def Witness {n m : ℕ} (lo hi : ℝ) (v a y : Table n m) (t : ℝ) :=
  1≤t ∧ (∀ r : QuotaRow n m, quotaRow r y ≤ t*quotaRhs lo hi r) ∧
    (∀ i, 0≤gain v a y t i) ∧ 1≤∑ i,gain v a y t i

theorem exists_iff {n m : ℕ} (lo hi : ℝ) (v a : Table n m) :
    (∃ t y, Witness lo hi v a y t) ↔ ¬ParetoOptimal lo hi v a := by
  classical
  have scale (c : ℝ) (z : Table n m) (i : Fin n) :
      fractionalValue v (c • z) i=c*fractionalValue v z i := by
    simp only [fractionalValue,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g _; ring
  constructor
  · rintro ⟨t,Y,ht,hq,hg,hs⟩ hpo
    have hpos : 0<t := lt_of_lt_of_le zero_lt_one ht
    let y := t⁻¹ • Y
    have fy : FractionalFeasible lo hi y := by
      apply (quotaRows_feasible _ _ _).2
      intro r
      have h := mul_le_mul_of_nonneg_left (hq r) (inv_nonneg.mpr hpos.le)
      simpa [y,map_smul,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hpos.ne'] using h
    have prod (i : Fin n) : gain v a Y t i=t*(fractionalValue v y i-fractionalValue v a i) := by
      dsimp [y]; rw [scale]; unfold gain; field_simp
    have weak (i) : fractionalValue v a i≤fractionalValue v y i := by
      have he := hg i
      rw [prod] at he
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hpos).mp he)
    apply hpo y fy; refine ⟨weak,?_⟩
    by_contra! none
    have z (i : Fin n) : gain v a Y t i=0 := by rw [prod,le_antisymm (none i) (weak i),sub_self,mul_zero]
    simp only [z,Finset.sum_const_zero] at hs
    linarith
  · intro h
    simp only [ParetoOptimal,not_forall,not_not] at h
    obtain ⟨y,fy,dom⟩ := h
    let d (i : Fin n) := fractionalValue v y i - fractionalValue v a i
    have hd (i) : 0≤d i := sub_nonneg.mpr (dom.1 i)
    obtain ⟨i,hi'⟩ := dom.2
    have ds : 0<∑ i,d i := Finset.sum_pos' (fun i _ => hd i) ⟨i,Finset.mem_univ _,sub_pos.mpr hi'⟩
    let t := 1+(∑ i,d i)⁻¹
    have ht : 1≤t := by dsimp [t]; linarith only [inv_nonneg.mpr ds.le]
    have ht' : 0≤t := zero_le_one.trans ht
    refine ⟨t,t • y,ht,?_,?_,?_⟩
    · intro r
      simpa only [map_smul,smul_eq_mul] using mul_le_mul_of_nonneg_left ((quotaRows_feasible _ _ _).mp fy r) ht'
    · intro j
      unfold gain; rw [scale,←mul_sub]
      exact mul_nonneg ht' (hd j)
    · have agree (j) : gain v a (t • y) t j=t*d j := by
        unfold gain d; rw [scale,mul_sub]
      simp only [agree,←Finset.mul_sum]
      rw [show t=1+(∑ i,d i)⁻¹ from rfl,add_mul,one_mul,inv_mul_cancel₀ ds.ne']
      linarith only [ds]
end FairDivision.FE.MixedManna.Interval.ParetoImprovement
