import SantaClaus.Applications.MinClique

/-! A unary first-crossing test for the polynomial and logarithmic SAT choices. -/
noncomputable section
namespace SantaClaus.MinGroup
open Complexity

def cost (B : ℕ) := B*(2*B+3)+1
def stretch (B : ℕ) := 2^(2*B+2)
def weight (d n : ℕ) := if d = 2 then roundsLog n + 1 else 1

def count (d B n : ℕ) := max 1 ((List.range (n+1)).findIdx fun i =>
  decide (n < cost B * (i+1)^(d+1) * weight d n))

def height (d B n : ℕ) := 24 * (stretch B * n / count d B n + 1)

variable (d B : ℕ)

theorem crossing {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ count d B n ∧ count d B n ≤ n ∧
    (count d B n = 1 ∨ cost B * count d B n ^ (d+1) * weight d n ≤ n) ∧
    n < cost B * (count d B n + 1) ^ (d+1) * weight d n := by
  let pred := fun i : ℕ => decide (n < cost B * (i+1)^(d+1) * weight d n)
  let i := (List.range (n+1)).findIdx pred
  have last : pred n = true := by
    apply decide_eq_true
    have hw : 1 ≤ weight d n := by unfold weight; split <;> omega
    have hc : 1 ≤ cost B := Nat.succ_pos _
    exact lt_of_lt_of_le (Nat.lt_succ_self n)
      ((Nat.le_self_pow (by omega : d+1 ≠ 0) _).trans
        ((Nat.le_mul_of_pos_left _ hc).trans (Nat.le_mul_of_pos_right _ hw)))
  have hi : i < (List.range (n+1)).length :=
    List.findIdx_lt_length_of_exists ⟨n,List.mem_range.mpr (by omega),last⟩
  obtain ⟨yes,no⟩ := (List.findIdx_eq (p := pred) hi).mp (show _ = i from rfl)
  simp only [List.length_range] at hi
  simp only [List.getElem_range,pred,decide_eq_true_eq,decide_eq_false_iff_not] at yes no
  change 1 ≤ max 1 i ∧ max 1 i ≤ n ∧ _ ∧ _
  refine ⟨by omega,by omega,?_,?_⟩
  · change max 1 i = 1 ∨ cost B * max 1 i ^ (d+1) * weight d n ≤ n
    by_cases h : i ≤ 1
    · exact Or.inl (by omega)
    right
    rw [show max 1 i = i-1+1 by omega]
    exact le_of_not_gt (no (i-1) (by omega))
  · exact lt_of_lt_of_le yes (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (le_max_right 1 i) 1) _)))

-- uses: roundsLog_eq
theorem count_fp (n : Word → ℕ) (hn : UnaryFn n) :
    UnaryFn fun w => count d B (n w) := by
  have hw : UnaryFn fun w => weight d (n w) := by
    unfold weight
    by_cases h : d = 2
    · simp only [h,↓reduceIte,roundsLog_eq]
      exact ((UnaryFn.const 2).clog ((UnaryFn.const 2).mul hn)).add (UnaryFn.const 1)
    · simp only [h,↓reduceIte]
      exact UnaryFn.const _
  have hi := (UnaryFn.index.add (UnaryFn.const 1)).pow_const (d+1)
  have hp := FPPred.lt hn.lift (((UnaryFn.const (cost B)).mul hi).mul hw.lift)
  apply ((UnaryFn.const 1).max ((hn.add (UnaryFn.const 1)).find hp)).of_eq
  intro w
  simp only [count,pairFst_pair,pairSnd_pair,List.length_replicate]

-- uses: count_fp
theorem height_fp (n : Word → ℕ) (hn : UnaryFn n) :
    UnaryFn fun w => height d B (n w) := by
  exact (UnaryFn.const 24).mul
    ((((UnaryFn.const (stretch B)).mul hn).div (count_fp d B n hn)).add (UnaryFn.const 1))

theorem stretching : 2 ≤ stretch B ∧ B*(2*B+3) ≤ stretch B := by
  have h : B < 2^B := Nat.lt_two_pow_self
  constructor
  · exact (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · unfold stretch
    rw [show 2*B+2 = B+(B+2) by omega,pow_add,pow_add]
    exact Nat.mul_le_mul h.le (by norm_num; omega)

theorem height_interval {n t : ℕ} (ht : 1 ≤ t) (hn : t ≤ n)
    (he : t = count d B n) :
    24 * (stretch B*n) ≤ height d B n * t ∧
    height d B n * t ≤ 48 * (stretch B*n) := by
  have hs : 0 < stretch B := by unfold stretch; positivity
  have ht' := hn.trans (Nat.le_mul_of_pos_left n hs)
  have low := Nat.lt_mul_div_succ (stretch B*n) ht
  have high := Nat.div_mul_le_self (stretch B*n) t
  rw [height,← he,mul_assoc,add_mul,one_mul]
  rw [mul_comm t,add_mul,one_mul] at low
  constructor <;> omega

end SantaClaus.MinGroup
