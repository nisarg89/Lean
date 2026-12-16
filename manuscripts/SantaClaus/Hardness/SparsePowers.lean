import SantaClaus.Hardness.SparseBudget
import Mathlib

/-! Dyadic bounds for the number of visits and the leaf instance size. -/
noncomputable section
namespace SantaClaus.Sparse

structure Exponents (ρ : ℝ) (q : ℕ) (τ : ℝ) : Prop where
  positive : 0 < q
  first : 0 < τ
  last : τ < 1
  base : (q:ℝ)⁻¹ ≤ τ
  visits : 1 - (q:ℝ)⁻¹ ≤ τ
  leaf : (1+(q:ℝ)⁻¹*4)*ρ ≤ τ

theorem exponents (ρ : ℝ) (hρ : 0 < ρ) (h : ρ < 1) : ∃ q τ, Exponents ρ q τ := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max 1 (4*ρ/(1-ρ)))
  obtain ⟨hq1,hqρ⟩ := max_lt_iff.mp hq
  have hp : (0:ℝ) < q := lt_trans zero_lt_one hq1
  have hq' : 0 < q := by exact_mod_cast hp
  have hh : (q:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hi : (1+(q:ℝ)⁻¹*4)*ρ < 1 := by
    have hmul := (div_lt_iff₀ (by linarith : 0 < 1-ρ)).mp hqρ
    field_simp
    linarith
  let a := (q:ℝ)⁻¹
  let c := (1+a*4)*ρ
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  refine ⟨q,max a (max (1-a) c),hq',ha.trans_le (le_max_left _ _),
    max_lt hh (max_lt (by linarith) hi),le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem dyadic {q : ℕ} (hq : 0 < q) (v : ℕ) :
    0 < budget q v ∧ v+1 ≤ (2*budget q v)^q ∧
    (budget q v:ℝ) ≤ ((v:ℝ)+1)^(q:ℝ)⁻¹ ∧
    ((v:ℝ)+1)^(q:ℝ)⁻¹ ≤ 2*(budget q v:ℝ) := by
  let i := Nat.log 2 (v+1)
  have hs : 0 < budget q v := by unfold budget; positivity
  have hl : budget q v ^ q ≤ v+1 := by
    unfold budget
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self i q)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hu : v+1 ≤ (2*budget q v)^q := by
    unfold budget
    rw [←pow_succ',←pow_mul]
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (v+1)).le.trans
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [mul_comm]
    exact Nat.lt_mul_div_succ i hq
  refine ⟨hs,hu,?_,?_⟩
  · rw [Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
      Real.rpow_natCast]
    exact_mod_cast hl
  · rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity),
      Real.rpow_natCast]
    exact_mod_cast hu

theorem visits_bound {q : ℕ} {ρ τ : ℝ} (h : Exponents ρ q τ) (v : ℕ) :
    (v:ℝ) / budget q v ≤ 2*((v:ℝ)+1)^τ := by
  obtain ⟨hs,_,_,hu⟩ := dyadic h.positive v
  have hx : 1 ≤ (v:ℝ)+1 := by simp
  rw [div_le_iff₀ (by positivity : (0:ℝ) < budget q v)]
  calc
    _ ≤ (v:ℝ)+1 := by linarith
    _ = ((v:ℝ)+1)^(1-(q:ℝ)⁻¹) * ((v:ℝ)+1)^(q:ℝ)⁻¹ := by
      rw [←Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one]
    _ ≤ ((v:ℝ)+1)^τ * (2*(budget q v:ℝ)) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx h.visits) hu (by positivity) (by positivity)
    _ = _ := by ring

theorem leaf_bound {q : ℕ} {ρ τ : ℝ} (h : Exponents ρ q τ) (hρ : 0 < ρ)
    (K v n : ℕ) (hn : n ≤ v + 8*K^2*(budget q v)^4*v + 1) :
    (n:ℝ)^ρ ≤ (1+8*(K:ℝ)^2)^ρ * ((v:ℝ)+1)^τ := by
  let x := (v:ℝ)+1
  let a := (q:ℝ)⁻¹
  have hx : 1 ≤ x := by simp [x]
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hs : (budget q v:ℝ) ≤ x^a := (dyadic h.positive v).2.2.1
  have he : x^(1+a*4) = (x^a)^4*x := by
    rw [Real.rpow_add hx',Real.rpow_one,mul_comm]
    congr 1
    simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast hx'.le a 4
  have hu : x ≤ x^(1+a*4) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx (le_add_of_nonneg_right (by unfold a; positivity) : (1:ℝ) ≤ 1+a*4))
  have hn' : (n:ℝ) ≤ v + 8*(K:ℝ)^2*(budget q v:ℝ)^4*v + 1 := by exact_mod_cast hn
  have hz : (n:ℝ) ≤ (1+8*(K:ℝ)^2)*x^(1+a*4) := by
    rw [add_mul,one_mul]
    apply hn'.trans
    rw [add_right_comm]
    refine add_le_add hu ?_
    rw [he,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 4)
      (by positivity)) (by unfold x; linarith) (by positivity) (by positivity)
  apply (Real.rpow_le_rpow (by positivity) hz hρ.le).trans
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hx'.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx h.leaf)
    (by positivity)

end SantaClaus.Sparse
