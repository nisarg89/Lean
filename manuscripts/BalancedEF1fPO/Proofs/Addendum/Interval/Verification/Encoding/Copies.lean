import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Model

/-! Aggregation and lifting of equal copies for rectangular interval-constrained assignments. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval
open FairDivision.Optimization

def copyTable {n m : ℕ} (r : ℕ) (v : Fin n → Fin m → ℝ) (i : Fin n) (t : Fin (m*r)) : ℝ :=
  v i (finProdFinEquiv.symm t).1

noncomputable def copyMean {n m r : ℕ} (X : Fin n → Fin (m*r) → ℝ) (i : Fin n) (g : Fin m) : ℝ :=
  (∑ c : Fin r, X i (finProdFinEquiv (g,c)))/r

theorem sum_copy_table {m r : ℕ} (f : Fin (m*r) → ℝ) :
    (∑ t, f t) = ∑ g : Fin m, ∑ c : Fin r, f (finProdFinEquiv (g,c)) := by
  calc
    _ = ∑ t : Fin m × Fin r, f (finProdFinEquiv t) := (finProdFinEquiv.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

theorem mean_lift {n m r : ℕ} (hr : 0 < r) (x : Fin n → Fin m → ℝ) : copyMean (copyTable r x) = x := by
  funext i g
  simp [copyMean,copyTable,hr.ne']

theorem copy_cross_sum {n m r : ℕ} (hr : 0 < r) (v : Fin n → Fin m → ℝ)
    (X : Fin n → Fin (m*r) → ℝ) (i j : Fin n) :
    (∑ t, X j t * copyTable r v i t) = (r:ℝ)*∑ g, copyMean X j g * v i g := by
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [sum_copy_table, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  simp only [copyTable,Equiv.symm_apply_apply,copyMean,← Finset.sum_mul]
  field_simp

theorem copy_lift_feasible {n m r : ℕ} (hr : 0 < r) (lo hi : ℝ) (x : Fin n → Fin m → ℝ)
    (hx : FractionalFeasible lo hi x) : FractionalFeasible (r*lo) (r*hi) (copyTable r x) := by
  refine ⟨fun i t => hx.1 i _,fun t => hx.2.1 _,?_⟩
  intro i
  have hsum : (∑ t, copyTable r x i t) = (r:ℝ)*∑ g, x i g := by
    rw [sum_copy_table,Finset.mul_sum]
    simp [copyTable]
  rw [hsum]
  exact ⟨mul_le_mul_of_nonneg_left (hx.2.2 i).1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left (hx.2.2 i).2 (Nat.cast_nonneg _)⟩

theorem copy_mean_feasible {n m r : ℕ} (hr : 0 < r) (lo hi : ℝ) (X : Fin n → Fin (m*r) → ℝ)
    (hX : FractionalFeasible (r*lo) (r*hi) X) : FractionalFeasible lo hi (copyMean X) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  refine ⟨fun i g => div_nonneg (Finset.sum_nonneg fun c _ => hX.1 i _) hr'.le,?_,?_⟩
  · intro g
    unfold copyMean
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [hX.2.1, hr.ne']
  · intro i
    have he : (∑ g, copyMean X i g) = (∑ t, X i t)/r := by
      simp only [copyMean,← Finset.sum_div]
      rw [sum_copy_table]
    rw [he]
    exact ⟨(le_div_iff₀ hr').2 (by simpa only [mul_comm] using (hX.2.2 i).1),
      (div_le_iff₀ hr').2 (by simpa only [mul_comm] using (hX.2.2 i).2)⟩

theorem copy_mean_supported {n m r : ℕ} (hr : 0 < r) (lo hi : ℝ) (v : Fin n → Fin m → ℝ)
    (X : Fin n → Fin (m*r) → ℝ) (w : Fin n → ℝ) (hw : Supported (r*lo) (r*hi) (copyTable r v) X w) :
    Supported lo hi v (copyMean X) w := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have he (Y : Fin n → Fin (m*r) → ℝ) :
      weightedWelfare (copyTable r v) w Y = (r:ℝ) * weightedWelfare v w (copyMean Y) := by
    unfold weightedWelfare fractionalValue
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [copy_cross_sum hr v Y i i]
    ring
  refine ⟨hw.1,?_⟩
  intro y hy
  have h := hw.2 (copyTable r y) (copy_lift_feasible hr lo hi y hy)
  rw [he,he,mean_lift hr] at h
  exact (mul_le_mul_iff_right₀ hr').mp h

theorem copy_mean_envy {n m r : ℕ} (hr : 0 < r) (v : Fin n → Fin m → ℝ) (V : ℝ)
    (hV : 0 ≤ V) (hv : ∀ i g, |v i g| ≤ V) (A : Allocation n (m*r))
    (hef : IsEF11 (additiveAsBundleValue (copyTable r v)) A) (i j : Fin n) :
    (∑ g, copyMean (integralFractional A) j g * v i g) ≤ fractionalValue v (copyMean (integralFractional A)) i+2*V/r := by
  obtain ⟨C,G,hC,hG,hEF⟩ := hef i j
  let u := copyTable r v
  have hd (S : Finset (Fin (m*r))) (hS : S.card ≤ 1) : |additiveValue u i S| ≤ V := by
    calc
      _ ≤ ∑ t ∈ S, |u i t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ S,V := Finset.sum_le_sum (fun t _ => hv i (finProdFinEquiv.symm t).1)
      _ = (S.card:ℝ)*V := by simp
      _ ≤ V := by simpa using mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ 1 by exact_mod_cast hS) hV
  have hc (k : Fin n) : additiveValue u i (bundle A k) = (r:ℝ)*∑ g, copyMean (integralFractional A) k g * v i g := by
    rw [← copy_cross_sum hr v (integralFractional A) i k]
    simp [u,additiveValue,bundle,integralFractional,Finset.sum_filter]
  have hsplit (D : Finset (Fin (m*r))) (k : Fin n) (hD : CanDeleteOne D (bundle A k)) :
      additiveValue u i (bundle A k \ D) + additiveValue u i D = additiveValue u i (bundle A k) :=
    Finset.sum_sdiff (f := u i) hD.1
  change additiveValue u i (bundle A j \ G) ≤ additiveValue u i (bundle A i \ C) at hEF
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hf : (r:ℝ)*((∑ g, copyMean (integralFractional A) j g*v i g)-
      (∑ g, copyMean (integralFractional A) i g*v i g)) ≤ 2*V := by
    linarith only [hc i,hc j,hsplit G j hG,hsplit C i hC,hEF,(abs_le.mp (hd G hG.2)).2,(abs_le.mp (hd C hC.2)).1]
  unfold fractionalValue
  rw [mul_comm (r:ℝ)] at hf
  linarith only [(le_div_iff₀ hr').2 hf]

theorem exists_copy_quotas {n m : ℕ} (hn : 0 < n) (lo hi : ℚ) (ha : DivisibleAdmissible n m lo hi)
    (T : ℕ) : ∃ (r : ℕ) (L H : ℤ), 0 < r ∧ T < r ∧ (L:ℝ) = r*(lo:ℝ) ∧
      (H:ℝ) = r*(hi:ℝ) ∧ Admissible n (m*r) L H := by
  let r := (T+1)*(lo.den*hi.den)
  let L : ℤ := ((T+1:ℕ):ℤ)*hi.den*lo.num
  let H : ℤ := ((T+1:ℕ):ℤ)*lo.den*hi.num
  have hd1 : 0 < lo.den := lo.den_pos
  have hd2 : 0 < hi.den := hi.den_pos
  have hr : 0 < r := by dsimp [r]; positivity
  have hT : T < r :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self T) (Nat.le_mul_of_pos_right _ (Nat.mul_pos hd1 hd2))
  have eL : (L:ℝ) = r*(lo:ℝ) := by
    dsimp [L,r]
    rw [Rat.cast_def]
    push_cast
    field_simp
  have eH : (H:ℝ) = r*(hi:ℝ) := by
    dsimp [H,r]
    rw [Rat.cast_def]
    push_cast
    field_simp
  refine ⟨r,L,H,hr,hT,eL,eH,?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha' : 0 ≤ (lo:ℝ) ∧ (lo:ℝ) ≤ (m:ℝ)/n ∧ (m:ℝ)/n ≤ (hi:ℝ)  := by
    obtain ⟨hl,hm,hh⟩ := ha
    exact ⟨by exact_mod_cast hl,by simpa only [Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).2 hm,
      by simpa only [Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).2 hh⟩
  have h1 := (le_div_iff₀ hn').1 ha'.2.1
  have h2 := (div_le_iff₀ hn').1 ha'.2.2
  have hLpos : 0 ≤ L := by exact_mod_cast (eL ▸ mul_nonneg (Nat.cast_nonneg r) ha'.1: 0 ≤ (L:ℝ))
  have hHpos : 0 ≤ H := by
    have hh := (ha'.1.trans ha'.2.1).trans ha'.2.2
    exact_mod_cast (eH ▸ mul_nonneg (Nat.cast_nonneg r) hh: 0 ≤ (H:ℝ))
  have hl : L.toNat*n ≤ m*r := by
    have hl : (L:ℝ)*n ≤ (m:ℝ)*r := by rw [eL]; linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) r)]
    exact_mod_cast (by simpa only [Int.toNat_of_nonneg hLpos] using (show L*(n:ℤ) ≤ ((m*r:ℕ):ℤ) by exact_mod_cast hl) :
      ((L.toNat:ℤ)*n) ≤ ((m*r:ℕ):ℤ))
  have hh : m*r ≤ H.toNat*n := by
    have hh : (m:ℝ)*r ≤ (H:ℝ)*n := by rw [eH]; linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) r)]
    exact_mod_cast (by simpa only [Int.toNat_of_nonneg hHpos] using (show ((m*r:ℕ):ℤ) ≤ H*(n:ℤ) by exact_mod_cast hh) :
       ((m*r:ℕ):ℤ) ≤ (H.toNat:ℤ)*n)
  have hlo' := (Nat.le_div_iff_mul_le hn).2 hl
  have hup' : upperSize n (m*r) ≤ H.toNat := by
    let t := m*r
    have h1 : t/n*n ≤ t := Nat.div_mul_le_self t n
    have h2 := Nat.div_add_mod t n
    rw [Nat.mul_comm n (t/n)] at h2
    have h3 : t/n ≤ H.toNat := Nat.le_of_mul_le_mul_right (h1.trans hh) hn
    unfold upperSize
    by_cases h : t%n = 0
    · simpa [t,h] using h3
    · change t/n+(if t%n=0 then 0 else 1) ≤ H.toNat
      rw [if_neg h]
      by_contra! h'
      have h4 := Nat.mul_le_mul_right n (show H.toNat ≤ t/n by omega)
      change t ≤ H.toNat*n at hh
      omega
  constructor
  · simpa only [Int.toNat_of_nonneg hLpos] using (show (L.toNat:ℤ) ≤ ((m*r/n:ℕ):ℤ) by exact_mod_cast hlo')
  · simpa only [Int.toNat_of_nonneg hHpos] using (show ((upperSize n (m*r):ℕ):ℤ) ≤ (H.toNat:ℤ) by exact_mod_cast hup')

end FairDivision.FE.MixedManna.Interval
