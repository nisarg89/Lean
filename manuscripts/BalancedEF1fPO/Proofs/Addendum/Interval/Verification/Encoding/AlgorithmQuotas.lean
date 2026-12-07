import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.Grid

/-! Explicit quota clipping for algorithms with signed binary input bounds. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval

def lowerQuota (lo : ℤ) := lo.toNat
def upperQuota (m : ℕ) (hi : ℤ) := min m hi.toNat

theorem clipped_quota_model {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (lo hi : ℤ) (ha : Admissible n m lo hi) :
    let L := lowerQuota lo
    let H := upperQuota m hi
    0 < H ∧ L ≤ H ∧ H ≤ m ∧ Admissible n m L H ∧
      (∀ A : Allocation n m, IntegralFeasible lo hi A ↔ IntegralFeasible L H A) ∧
      (∀ x : Fin n → Fin m → ℝ, FractionalFeasible lo hi x ↔ FractionalFeasible L H x) := by
  let L := lowerQuota lo
  let H := upperQuota m hi
  have hdiv := Nat.div_le_self m n
  have hceil : upperSize n m ≤ m := by
    unfold upperSize
    split_ifs with h
    · omega
    · have hm' := Nat.mod_add_div m n
      have hn' := Nat.le_mul_of_pos_left (m/n) hn
      omega
  have hlow : L ≤ m/n := by
    change lo.toNat ≤ m / n
    exact Int.toNat_le.mpr ha.1
  have hupp : upperSize n m ≤ H := by dsimp [H,upperQuota]; have := ha.2; omega
  have hfc : m/n ≤ upperSize n m := by unfold upperSize; omega
  have hcepos : 0 < upperSize n m := by
    unfold upperSize
    split_ifs with h
    · have hm' := Nat.mod_add_div m n
      by_contra hbad
      have : m/n=0 := by omega
      rw [this,mul_zero,h] at hm'
      omega
    · omega
  have hpos := hcepos.trans_le hupp
  have hav : Admissible n m L H := ⟨by exact_mod_cast hlow,by exact_mod_cast hupp⟩
  have loNat : lo ≤ (L:ℤ) := by dsimp [L,lowerQuota]; omega
  have hiNat : (H:ℤ) ≤ hi := by dsimp [H,upperQuota]; have := ha.2; omega
  have frac (x : Fin n → Fin m → ℝ) : FractionalFeasible lo hi x ↔ FractionalFeasible L H x := by
    constructor
    · rintro ⟨h0,h1,rows⟩
      refine ⟨h0,h1,fun i => ⟨?_,?_⟩⟩
      · by_cases hl : lo < 0
        · have z : L = 0 := by dsimp [L,lowerQuota]; omega
          rw [z,Nat.cast_zero]; exact Finset.sum_nonneg (fun g _ => h0 _ _)
        · have eq : (L:ℤ)=lo := by dsimp [L,lowerQuota]; omega
          exact (show (L:ℝ)≤lo by exact_mod_cast eq.le).trans (rows i).1
      · have hrow : ∑ g,x i g ≤ (m:ℝ) := by
          have he (g) : x i g ≤ 1 := (Finset.single_le_sum (s := Finset.univ) (fun k _ => h0 k g) (Finset.mem_univ i)).trans_eq (h1 g)
          simpa using Finset.sum_le_sum (s := Finset.univ) (fun g _ => he g)
        rcases le_total m hi.toNat with h | h
        · simpa [H,upperQuota,min_eq_left h] using hrow
        · have eq : (H:ℤ)=hi := by dsimp [H,upperQuota]; have := ha.2; omega
          exact (rows i).2.trans (show (hi:ℝ)≤H by exact_mod_cast eq.ge)
    · rintro ⟨h0,h1,rows⟩
      exact ⟨h0,h1,fun i => ⟨(show (lo:ℝ)≤L by exact_mod_cast loNat).trans (rows i).1,
        (rows i).2.trans (by exact_mod_cast hiNat)⟩⟩
  refine ⟨hpos,hlow.trans (hfc.trans hupp),min_le_left _ _,hav,fun A => ?_,frac⟩
  exact (integralFractional_feasible_iff lo hi A).symm.trans ((frac (integralFractional A)).trans (by
    simpa only [Int.cast_natCast] using integralFractional_feasible_iff (L:ℤ) (H:ℤ) A))

theorem clipped_solution_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (lo hi : ℤ) (ha : Admissible n m lo hi)
    (v : Fin n → Fin m → ℝ) (A : Allocation n m) : IntegralSolution lo hi v A ↔
      IntegralSolution (lowerQuota lo) (upperQuota m hi) v A := by
  obtain ⟨_,_,_,_,hiP,hf⟩ := clipped_quota_model hn hm lo hi ha
  have frac (y : Fin n → Fin m → ℝ) : FractionalFeasible lo hi y ↔
      FractionalFeasible ((lowerQuota lo:ℤ):ℝ) ((upperQuota m hi:ℤ):ℝ) y := by
    simpa only [Int.cast_natCast] using hf y
  refine and_congr (hiP A) (and_congr_right (fun _ => ?_))
  unfold ParetoOptimal
  exact forall_congr' (fun y => imp_congr_left (frac y))

end FairDivision.FE.MixedManna.Interval
