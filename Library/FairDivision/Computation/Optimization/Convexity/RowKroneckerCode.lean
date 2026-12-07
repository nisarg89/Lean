import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Exponents for a polynomial that uses at most one variable from each row. -/

set_option autoImplicit false

namespace FairDivision.Optimization.RowKroneckerCode

def rowDigit {m : ℕ} (x : Fin m → ℕ) := ∑ g, x g*(g.val+1)
def exponent {n m : ℕ} (i : Fin n) (g : Fin m) := (g.val+1)*(m+1)^i.val
def code {n m : ℕ} (x : Fin n → Fin m → ℕ) := ∑ i, ∑ g, x i g*exponent i g

theorem rowDigit_decodes {m : ℕ} (x : Fin m → ℕ) (hx : ∑ g, x g ≤ 1) :
    rowDigit x ≤ m ∧ ∀ g, x g = if rowDigit x = g.val+1 then 1 else 0 := by
  classical
  by_cases h : ∃ g, x g ≠ 0
  · obtain ⟨a,ha⟩ := h
    have hpair := Finset.sum_le_one_iff.mp hx
    have ha1 : x a = 1 := (hpair a a (by simp) (by simp) ha ha).2
    have hother (b : Fin m) (hb : b ≠ a) : x b = 0 := by
      by_contra hz
      exact hb (hpair b a (by simp) (by simp) hz ha).1
    have hd : rowDigit x = a.val+1 := by
      unfold rowDigit
      rw [Finset.sum_eq_single a,ha1,one_mul]
      · intro b _ hb; rw [hother b hb,zero_mul]
      · simp
    rw [hd]
    refine ⟨a.isLt, ?_⟩
    intro b
    by_cases hab : a = b
    · subst b; simp [ha1]
    · have hv : a.val ≠ b.val := fun e => hab (Fin.ext e)
      simp [hv,hother b (Ne.symm hab)]
  · push Not at h
    have hd : rowDigit x = 0 := by simp [rowDigit,h]
    simp [hd,h]

private theorem digit_sum (b : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    Nat.ofDigits b (List.ofFn f) = ∑ i, f i*b^i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← Nat.mul_assoc, ← Finset.sum_mul]
    ring

private theorem code_eq {n m : ℕ} (x : Fin n → Fin m → ℕ) :
    code x = Nat.ofDigits (m+1) (List.ofFn (fun i => rowDigit (x i))) := by
  rw [digit_sum]
  simp only [code,exponent,rowDigit,Finset.sum_mul,mul_assoc]

private theorem digit_lt {n m : ℕ} (x : Fin n → Fin m → ℕ) (hx : ∀ i, ∑ g, x i g ≤ 1) :
    ∀ d ∈ List.ofFn (fun i => rowDigit (x i)), d < m+1 := by
  intro d hd
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact Nat.lt_succ_of_le (rowDigit_decodes _ (hx i)).1

theorem code_lt {n m : ℕ} (hm : 0 < m) (x : Fin n → Fin m → ℕ) (hx : ∀ i, ∑ g, x i g ≤ 1) :
    code x < (m+1)^n := by
  rw [code_eq]
  simpa using Nat.ofDigits_lt_base_pow_length (by omega : 1 < m+1) (digit_lt x hx)

theorem code_injective {n m : ℕ} (hm : 0 < m) {x y : Fin n → Fin m → ℕ}
    (hx : ∀ i, ∑ g, x i g ≤ 1) (hy : ∀ i, ∑ g, y i g ≤ 1) (h : code x = code y) : x = y := by
  rw [code_eq,code_eq] at h
  have he := Nat.ofDigits_inj_of_len_eq (by omega : 1 < m+1) (by simp) (digit_lt x hx) (digit_lt y hy) h
  have fields : (fun i => rowDigit (x i)) = (fun i => rowDigit (y i)) := List.ofFn_inj.mp he
  funext i g
  exact ((rowDigit_decodes _ (hx i)).2 g).trans (by rw [congrFun fields i]; exact ((rowDigit_decodes _ (hy i)).2 g).symm)

end FairDivision.Optimization.RowKroneckerCode
