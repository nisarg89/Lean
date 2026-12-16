import SantaClaus.Hardness.SparsePadding
import SantaClaus.Hardness.SparseRates
import SantaClaus.Hardness.SparseWires
import SantaClaus.Algorithm.ExchangeNumbers

/-! An integer budget test which dominates the worst-case SAT running time. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity
open scoped Classical

def beta (e : ℕ) : ℝ := ((e-1:ℕ):ℝ) * (1/(e:ℝ))
def ceiling (e N : ℕ) := ⌈((N^(e-1):ℕ):ℝ)^(1/(e:ℝ))⌉₊
def total (K q v : ℕ) := v + 8*K^2*(budget q v)^4*v + 1
def bound (C d e N : ℕ) := 2^(C+d*ceiling e N)
def index (x : Word) (j : ℕ) := cappedNat (fieldAt (x.drop 1) 0) (j+1)

def ample (B : Word → ℕ → Word) (K q C d e : ℕ) (x : Word) (j : ℕ) : Prop :=
  2 ≤ j ∧ index x j ≤ j ∧ 0 < (B x j).length ∧
    min (bound C d e (total K q (index x j))) (j+1) ≤ j

theorem beta_exists {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < 1) :
    ∃ e, 0 < e ∧ ρ ≤ beta e ∧ beta e < 1 := by
  obtain ⟨e,hq⟩ := exists_nat_gt (1/(1-ρ))
  have he : (0:ℝ) < e := lt_trans (one_div_pos.mpr (sub_pos.mpr h)) hq
  have he' : 0 < e := by exact_mod_cast he
  have ht := (div_lt_iff₀ (by linarith : 0 < 1-ρ)).mp hq
  refine ⟨e,he',?_,?_⟩
  · rw [beta,Nat.cast_sub (show 1 ≤ e from he'),Nat.cast_one]
    field_simp
    nlinarith
  · rw [beta,Nat.cast_sub (show 1 ≤ e from he'),Nat.cast_one]
    field_simp
    linarith

theorem bound_spec {ρ : ℝ} {e : ℕ} (hρ : 0 < ρ) (he : ρ ≤ beta e)
    (C d N : ℕ) (hN : 1 ≤ N) :
    (∀ n : ℕ, n ≤ N → C*((2:ℝ)^((n:ℝ)^ρ))^d ≤ bound C d e N) ∧
    (bound C d e N:ℝ) ≤ ((2^(C+d):ℕ):ℝ)*((2:ℝ)^((N:ℝ)^beta e))^d := by
  have hh : ceiling e N = ⌈(N:ℝ)^beta e⌉₊ := by
    rw [ceiling,beta,Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ N),Nat.cast_pow]
  have ha : (bound C d e N:ℝ) = (2:ℝ)^C * ((2:ℝ)^ceiling e N)^d := by
    rw [bound,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_comm d,pow_mul]
  rw [ha,hh]
  constructor
  · intro n hn
    have hx := (Real.rpow_le_rpow (by positivity)
      (show (n:ℝ) ≤ N by exact_mod_cast hn) hρ.le).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1:ℝ) ≤ N) he)
    refine mul_le_mul (by exact_mod_cast (Nat.lt_two_pow_self.le : C ≤ 2^C))
      (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity) (by positivity)
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hx.trans (Nat.le_ceil _))
  · have hx : (2:ℝ)^⌈(N:ℝ)^beta e⌉₊ ≤ 2*((2:ℝ)^((N:ℝ)^beta e)) := by
      rw [mul_comm,←Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0),←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Nat.ceil_lt_add_one (by positivity)).le
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx d) (by positivity)

theorem checks_enough {B : Word → ℕ → Word} (hb : FamilyFP B)
    (K q C d e : ℕ) (he : 0 < e) : Checks (ample B K q C d e) := by
  intro x j hx hj
  have h := hj.add (UnaryFn.const 1)
  have hi := cappedNat_fp (fieldAt_fp (drop_mem_FP hx (UnaryFn.const 1)) (UnaryFn.const 0)) h
  have hs := budget_fp q hi
  have hk := (UnaryFn.const 8).mul ((UnaryFn.const K).pow_const 2)
  have hn := (hi.add ((hk.mul (hs.pow_const 4)).mul hi)).add (UnaryFn.const 1)
  have ht := unary_ceil_root (hn.pow_const (e-1)) (UnaryFn.const e) (fun _ => he)
  have hu := (UnaryFn.const C).add ((UnaryFn.const d).mul ht)
  have hg := FPPred.le ((UnaryFn.const 2).powMin hu h) hj
  have hB := FPPred.lt (UnaryFn.const 0) (UnaryFn.length (hb hx hj))
  exact (FPPred.le (UnaryFn.const 2) hj).and ((FPPred.le hi hj).and (hB.and hg))

theorem enough_cnf (B : Word → ℕ → Word) (K q C d e v : ℕ)
    (cs : List (List (Fin v × Bool))) (j : ℕ) :
    let x := satBits (.cnf v cs)
    ample B K q C d e x j ↔
      2 ≤ j ∧ v ≤ j ∧ B x j ≠ [] ∧ bound C d e (total K q v) ≤ j := by
  intro x
  have hi : index x j = min v (j+1) := by
    unfold index x
    simp only [satBits,List.drop_succ_cons,List.drop_zero]
    rw [fieldAt_pack _ 0 (by simp)]
    change cappedNat (natBits v) (j+1) = _
    rw [cappedNat,natBits,Nat.fromBitsLE_bits]
  rw [ample,hi]
  by_cases hv : v ≤ j
  · rw [min_eq_left (Nat.le_succ_of_le hv)]
    simp [hv,List.length_pos_iff,min_le_iff]
  · have hh : ¬ min v (j+1) ≤ j := by omega
    simp [hh,hv]

end SantaClaus.Sparse
