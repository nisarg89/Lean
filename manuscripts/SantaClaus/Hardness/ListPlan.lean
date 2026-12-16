import SantaClaus.Hardness.GroupedSources

/-! Common arity and bit budgets for the list reductions. The last entry of
a row is reserved for the negated target or zero. -/
noncomputable section
namespace SantaClaus

structure ListPlan where
  B : ℕ
  k : ℕ
  V : ℕ
  t : ℕ
  H : ℕ

namespace ListPlan

def constant (B : ℕ) := 128*(B+4)

variable (p : ListPlan)
def q := p.V.size + 1
def slots := p.k / p.t + 1
def S := p.slots + 1
def indexBits := p.slots * p.q
def chunk := (p.B+4) * p.S * p.q
def base := 2 ^ p.chunk
def magnitude := 2 ^ (p.B * p.k * p.q)
def x := (p.k : ℝ) * lg (2*p.V)

structure Valid : Prop where
  positive : 1 ≤ p.t
  enough : p.t ≤ p.k
  nonempty : 1 ≤ p.V
  time : p.t ≤ p.H
  cost : (constant p.B : ℝ) * (p.x / p.t) ≤ p.H

variable {p}

-- uses:
theorem Valid.slots_bound (h : p.Valid) : p.k < p.t*p.slots ∧ p.t*p.S ≤ 3*p.k := by
  refine ⟨Nat.lt_mul_div_succ _ h.positive,?_⟩
  have hp := Nat.mul_div_le p.k p.t
  have := h.enough
  rw [S,slots,Nat.mul_succ,Nat.mul_succ]
  omega

-- uses:
theorem Valid.log_bound (h : p.Valid) : lg (2*p.V) ≤ p.q ∧ p.q ≤ 2*p.V.size := by
  have hv : 0 < p.V := h.nonempty
  have hs := Nat.size_pos.mpr hv
  unfold q
  refine ⟨?_,by omega⟩
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr
  rw [Real.rpow_natCast, pow_succ']
  have h' : (p.V : ℝ) ≤ 2^p.V.size := by
    exact_mod_cast (Nat.size_le.mp (le_refl p.V.size)).le
  exact mul_le_mul_of_nonneg_left h' (by norm_num)

-- uses: Valid.log_bound
theorem Valid.magnitude_bound (h : p.Valid) {n : ℕ} (hn : (n.size : ℝ) ≤ p.B * p.x) :
    n < p.magnitude := by
  have hh : (n.size : ℝ) ≤ (p.B : ℝ)*p.k*p.q := by
    rw [mul_assoc]
    exact hn.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h.log_bound.1 (by positivity)) (by positivity))
  exact Nat.size_le.mp (by exact_mod_cast hh)

-- uses: Valid.slots_bound
theorem Valid.cover (h : p.Valid) :
    p.magnitude < p.base ^ p.t ∧ p.t*p.S*p.magnitude < p.base ^ p.t := by
  have ht := h.positive
  have hs : 1 ≤ p.S := Nat.succ_pos _
  have hq : 1 ≤ p.q := Nat.succ_pos _
  have hk : p.k ≤ p.t*p.S := by
    exact h.slots_bound.1.le.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have he : p.t*p.S + p.B*p.k*p.q ≤ p.chunk*p.t := by
    have h₁ := Nat.mul_le_mul_right p.q (Nat.mul_le_mul_left p.B hk)
    have h₂ := Nat.le_mul_of_pos_right (p.t*p.S) hq
    unfold chunk
    linarith only [h₁,h₂, Nat.zero_le (p.t*p.S*p.q)]
  have hbig : p.t*p.S*p.magnitude < p.base ^ p.t := by
    rw [magnitude, base, ← Nat.pow_mul]
    calc
      _ < 2^(p.t*p.S) * 2^(p.B*p.k*p.q) :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      _ ≤ _ := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) he
  exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.mul_pos ht hs)) hbig,hbig⟩

-- uses:
theorem base_gt (p : ListPlan) : p.S+2 < p.base := by
  have hS : 1 ≤ p.S := Nat.succ_pos _
  have hq : 1 ≤ p.q := Nat.succ_pos _
  have h : p.S + 2 ≤ p.chunk := by
    have h₁ : 4*p.S ≤ (p.B+4)*p.S := Nat.mul_le_mul_right _ (by omega)
    exact (show p.S+2 ≤ 4*p.S by omega).trans
      (h₁.trans (Nat.le_mul_of_pos_right _ hq))
  exact lt_of_le_of_lt h Nat.lt_two_pow_self

-- uses: Valid.slots_bound Valid.log_bound vertexLabels_budget
theorem Valid.chunk_bound (h : p.Valid) : 128*p.chunk ≤ 6*p.H := by
  have h₀ : 8 * (((16*(p.B+4)*p.k : ℕ) : ℝ) * lg (2*p.V) / p.t) ≤ p.H := by
    have hc := h.cost
    unfold constant x at hc
    push_cast at hc ⊢
    convert hc using 1
    ring
  have h₁ := vertexLabels_budget (H := p.H) h.positive h.nonempty h₀
  have h₂ := Nat.mul_le_mul h.slots_bound.2 h.log_bound.2
  have h₃ := Nat.mul_le_mul_left (128*(p.B+4)) h₂
  apply Nat.le_of_mul_le_mul_right (c := p.t) _ h.positive
  unfold chunk
  linarith only [h₁,h₃]

-- uses: Valid.chunk_bound
theorem Valid.ports (h : p.Valid) :
    2*(p.indexBits + 4*(p.chunk+1)) ≤ p.H := by
  have hs : 1 ≤ p.S := Nat.succ_pos _
  have hq : 1 ≤ p.q := Nat.succ_pos _
  have hl : 1 ≤ p.chunk := Nat.mul_pos (Nat.mul_pos (by omega) hs) hq
  have hi : p.indexBits ≤ p.chunk :=
    Nat.mul_le_mul_right p.q ((Nat.le_succ p.slots).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0 < p.B+4)))
  have he := h.chunk_bound
  omega

-- uses: Valid.ports Valid.slots_bound
theorem Valid.padding (h : p.Valid) :
    p.indexBits ≤ p.H ∧ p.chunk+1 ≤ p.H ∧ p.V ≤ 2^p.H ∧ p.k ≤ p.H^2 := by
  have hq : 1 ≤ p.q := Nat.succ_pos _
  have hs : 1 ≤ p.slots := Nat.succ_pos _
  have he := h.ports
  have hi : p.indexBits ≤ p.H := by omega
  have hq' := (Nat.le_mul_of_pos_left p.q hs).trans hi
  have hs' := (Nat.le_mul_of_pos_right p.slots hq).trans hi
  have hv : p.V.size ≤ p.H := (Nat.le_succ _).trans hq'
  refine ⟨hi, by omega, (Nat.size_le.mp hv).le, ?_⟩
  rw [pow_two]
  exact h.slots_bound.1.le.trans (Nat.mul_le_mul h.time hs')

end ListPlan
end SantaClaus
