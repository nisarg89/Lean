import SantaClaus.Hardness.SATLogFits

/-! A common height and grouping estimate for the logarithmic SAT bounds. -/
noncomputable section
namespace SantaClaus.SATLogRates
open Filter Topology

def Charge (α : ℕ → ℝ) (f g : ℕ → ℝ) : Prop :=
  ∀ C : ℕ, 0 < C → ∃ R : ℝ, 1 ≤ R ∧ ∀ K : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ (H : ℝ) (z : ℕ), f n ≤ H → H ≤ K * f n → 1 ≤ z →
      H ≤ C * lg z → lg z ≤ C * H → C * lg (2 * α z) * (g n)^3 ≤ R * H

def Accurate (g : ℕ → ℝ) (base : ℕ → ℕ) (p : ℝ) : Prop :=
  ∃ P : ℝ, 1 ≤ P ∧ ∀ᶠ n : ℕ in atTop, 1 ≤ base n ∧
    g n ≤ P * (base n : ℝ)^p ∧ 2 * (base n : ℝ)^p ≤ P * g n

-- uses:
theorem groups {P R g : ℝ} {J m : ℕ} (hP : 1 ≤ P) (hR : 1 ≤ R)
    (hJ : (P+1)*R ≤ J) (hg : (J : ℝ) ≤ g) (hl : g ≤ P*m) (hu : (m : ℝ) ≤ P*g) :
    let t := m/J+1
    R*t ≤ g ∧ g ≤ P*J*t := by
  let t := m/J+1
  have hJ' : 0 < J := by
    have h : 0 < (J : ℝ) := lt_of_lt_of_le (by positivity) hJ
    exact_mod_cast h
  have a : (J : ℝ)*t ≤ m+J := by
    exact_mod_cast (show J*t ≤ m+J by
      unfold t
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm J (m/J)]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) J)
  have b : (m : ℝ) ≤ J*t := by exact_mod_cast (Nat.lt_mul_div_succ m hJ').le
  constructor
  · apply le_of_mul_le_mul_left _ (by linarith : 0 < P+1)
    calc
      _ = (P+1)*R*t := by ring
      _ ≤ (J:ℝ)*t := by gcongr
      _ ≤ (m:ℝ)+J := a
      _ ≤ P*g+g := add_le_add hu hg
      _ = _ := by ring
  · rw [mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left b (by linarith))

-- uses: PowerControl.height_bounds
theorem scale {P R f g : ℝ} {D J n t : ℕ}
    (hP : 1 ≤ P) (hR : 1 ≤ R) (hf : 1 ≤ f) (he : f*g = n) (hc : g^3 ≤ f)
    (hD : 1 ≤ D) (ht : 1 ≤ t) (hu : R*t ≤ g) (hl : g ≤ P*J*t) :
    let H := PowerControl.height D 3 n 1 t
    t ≤ n ∧ f ≤ H ∧ (H : ℝ) ≤ (4*D*(P*J)+D)*f := by
  have h₁ : (t:ℝ) ≤ g :=
    (le_mul_of_one_le_left (Nat.cast_nonneg t) hR).trans hu
  have h₀ : 0 < (t:ℝ) := by positivity
  have ht' : t ≤ n := by
    exact_mod_cast (h₁.trans ((le_mul_of_one_le_left (h₀.le.trans h₁) hf).trans_eq he))
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have h₂ : f ≤ (n:ℝ) / t := (le_div_iff₀ h₀).mpr
    ((mul_le_mul_of_nonneg_left h₁ (by linarith)).trans_eq he)
  have h₃ : (n:ℝ) / t ≤ (P*J)*f := by
    rw [div_le_iff₀ h₀, ← he]
    exact (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ f)).trans_eq (by ring)
  have h₄ : (t:ℝ)^3 ≤ f := (pow_le_pow_left₀ h₀.le h₁ 3).trans hc
  obtain ⟨lo,hi⟩ := PowerControl.height_bounds (D := D) (a := 3) (V := 1) le_rfl ht ht'
  have hg : lg 2 = 1 := Real.logb_self_eq_one (by norm_num)
  simp only [Nat.cast_one,mul_one,hg] at lo hi
  refine ⟨ht',?_,?_⟩
  · exact ((le_mul_of_one_le_left (by linarith : 0 ≤ f) hd).trans
      (mul_le_mul_of_nonneg_left (h₂.trans (le_max_left _ _)) (by positivity))).trans lo
  · apply hi.trans
    calc
      _ ≤ 4*D*((P*J)*f) + D*f := by gcongr
      _ = _ := by ring

-- uses: PowerControl.margin
theorem enough {α : ℕ → ℝ} {C t : ℕ} {H R g : ℝ} (ha : Factor α)
    (hC : 0 < C) (ht : 1 ≤ t) (hR : 1 ≤ R) (hu : R*t ≤ g)
    (h : ∀ z : ℕ, 1 ≤ z → H ≤ C * lg z → lg z ≤ C * H →
      C * lg (2 * α z) * g^3 ≤ R * H) : PowerControl.Enough α C t 3 H := by
  apply PowerControl.margin ha hC ht
  intro z hz hl hh
  have hp : 1 ≤ 2 * α z := by linarith [ha z hz]
  have hn : 0 ≤ lg (2 * α z) := Real.logb_nonneg (by norm_num) hp
  have hrr : R ≤ R^3 := by
    simpa using pow_le_pow_right₀ hR (by decide : 1 ≤ 3)
  have hpay : R * (t:ℝ)^3 ≤ g^3 := by
    apply (mul_le_mul_of_nonneg_right hrr (by positivity : 0 ≤ (t:ℝ)^3)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hu 3
  apply le_of_mul_le_mul_left _ (by linarith : 0 < R)
  calc
    _ = (C : ℝ) * lg (2*α z) * (R * (t:ℝ)^3) := by ring
    _ ≤ (C : ℝ) * lg (2*α z) * g^3 := by gcongr
    _ ≤ _ := h z hz hl hh

-- uses: groups scale enough
theorem fits {α f g : ℕ → ℝ} {base : ℕ → ℕ} {p : ℝ}
    (ha : Factor α) (hf : ∀ n, 0 ≤ f n) (ht : Tendsto g atTop atTop)
    (he : ∀ᶠ n : ℕ in atTop, f n * g n = n ∧ (g n)^3 ≤ f n)
    (hb : Accurate g base p) (hc : Charge α f g) : Fits α f base p := by
  have bounds : ∀ᶠ n : ℕ in atTop, 1 ≤ f n ∧ (n:ℝ) ≤ f n ^ 2 := by
    filter_upwards [he,ht.eventually (eventually_ge_atTop 1)] with n hn hg
    have hgf : g n ≤ f n := le_trans (by
      simpa using pow_le_pow_right₀ hg (by decide : 1 ≤ 3)) hn.2
    exact ⟨hg.trans hgf, by rw [←hn.1, pow_two]; exact mul_le_mul_of_nonneg_left hgf (hf n)⟩
  refine ⟨hf,bounds,?_⟩
  intro B C hC
  obtain ⟨P,hP,hbase⟩ := hb
  obtain ⟨R,hR,hcharge⟩ := hc C hC
  obtain ⟨J,hJ⟩ := exists_nat_ge ((P+1)*R)
  have hj : 1 ≤ J := by
    have : (1:ℝ) ≤ J := (one_le_mul_of_one_le_of_one_le (by linarith) hR).trans hJ
    exact_mod_cast this
  let D := B+1
  obtain ⟨K,hK⟩ := exists_nat_ge (4*(D:ℝ)*(P*J)+D)
  refine ⟨D,J,K,Nat.succ_pos _,Nat.le_succ _,hj,?_⟩
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (J:ℝ)),
    he,hbase,bounds,hcharge K] with n hn hg hprod hb' hf' hcost
  refine ⟨hn,hb'.1,?_⟩
  intro m hm hm'
  let t := m/J+1
  let H := PowerControl.height D 3 n 1 t
  obtain ⟨hu,hl⟩ := groups hP hR hJ hg
    (hb'.2.1.trans (mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ P))) (hm'.trans hb'.2.2)
  obtain ⟨ht,h₁,h₂⟩ := scale hP hR hf'.1 hprod.1 hprod.2 (D := D) (Nat.succ_pos _)
    (t := t) (Nat.succ_pos _) hu hl
  have h₃ : (H:ℝ) ≤ K*f n :=
    h₂.trans (mul_le_mul_of_nonneg_right hK (hf n))
  exact ⟨ht,h₃,enough ha hC (Nat.succ_pos _) hR hu
    (fun z hz => hcost H z h₁ h₃ hz)⟩

end SantaClaus.SATLogRates
