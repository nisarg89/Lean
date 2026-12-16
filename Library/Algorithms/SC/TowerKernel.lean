module

public import Algorithms.SC.TowerSpan

/-! A polynomial bound for clearing the denominators, and the exact Frobenius test. -/
public section
noncomputable section
namespace SantaClaus.Tower
open FunctionField.GarciaStichtenoth TauCeti TauCeti.AlgebraicGeometry

@[expose] def width (n m : ℕ) := m / 128^n + 1 + 128 * clearing n
@[expose] def slack (n : ℕ) := 128^n + 3 * clearing n * (128 * 128^n)
@[expose] def exponent (n : ℕ) := (128 * 128^n)^4

theorem widthLower (n m : ℕ) :
    m + clearing n * (128 * 128^n) ≤ width n m * 128^n := by
  have h := Nat.lt_mul_div_succ m (by positivity : 0 < 128^n)
  unfold width
  nlinarith

theorem widthUpper (n m : ℕ) :
    width n m * 128^n + 2 * clearing n * (128 * 128^n) ≤ m + slack n := by
  have h := Nat.div_mul_le_self m (128^n)
  unfold width slack
  nlinarith

theorem exponentPow (n : ℕ) : exponent n = 16384 ^ (2*(n+1)) := by
  unfold exponent
  rw [← pow_succ', ← pow_mul, show (16384 : ℕ) = 128 ^ 2 by decide, ← pow_mul]
  congr 1
  ring

theorem slackSmall (n : ℕ) : slack n < exponent n := by
  have h : 1 ≤ 128 ^ n := Nat.one_le_pow n 128 (by decide)
  have h1 := pow_le_pow_right₀ h (by decide : 1 ≤ 4)
  have h3 := pow_le_pow_right₀ h (by decide : 3 ≤ 4)
  unfold slack exponent clearing
  rw [pow_one] at h1
  nlinarith

variable {K : Type*} [Field K] {n d : ℕ}
@[expose] def clearFactor (K : Type*) [Field K] (n : ℕ) :=
  branch K n ^ clearing n

theorem wordNonzero (a : Indices n d) : word K n d a ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ (genNonzero _))
    (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (genNonzero _))

theorem wordLower (Q : Place K (fullField K 128 n)) (a : Indices n d) :
    (a.1.val : ℤ) * Q.ord (gen K 128 n 0) - (clearing n : ℤ) * |Q.ord (branch K n)| ≤
      Q.ord (word K n d a) := by
  let C := 128 ^ n * |Q.ord (branch K n)|
  have hC : 0 ≤ C := by unfold C; positivity
  have hl (i : Fin n) :
      -(128 * C) ≤ Q.ord (gen K 128 n i.succ ^ (a.2 i).val) := by
    have ht : ((a.2 i).val : ℤ) ≤ 128 := by exact_mod_cast (a.2 i).isLt.le
    have hv : -C ≤ Q.ord (gen K 128 n i.succ) :=
      neg_le_of_abs_le (orderGenBound Q i.succ)
    rw [Q.ord_pow]
    nlinarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (a.2 i).val),
      mul_le_mul_of_nonneg_right ht hC]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hn : (n : ℤ) ≤ 128 ^ n := by
    exact_mod_cast (Nat.lt_pow_self (n := n) (by decide : 1 < 128)).le
  have hT : -(↑(clearing n) : ℤ) * |Q.ord (branch K n)| ≤ n * -(128 * C) := by
    have hh := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 128 * C)
    unfold clearing
    push_cast
    unfold C at *
    nlinarith
  unfold word
  have hnz : ∀ i ∈ (Finset.univ : Finset (Fin n)), gen K 128 n i.succ ^ (a.2 i).val ≠ 0 :=
    fun _ _ => pow_ne_zero _ (genNonzero _)
  rw [Q.ord_mul (pow_ne_zero _ (genNonzero _)) (Finset.prod_ne_zero_iff.mpr hnz),
    Q.ord_pow, Q.ord_prod _ hnz, sub_eq_add_neg, ← neg_mul]
  exact add_le_add le_rfl (hT.trans hs)

variable [Fintype K] (hc : Fintype.card K = 128^2)

@[expose] def sections (n m : ℕ) : Submodule K (fullField K 128 n) :=
  riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint (fullFieldInftyPlace K hc n))

theorem numerator {m : ℕ} {z : fullField K 128 n} (h : z ∈ sections hc n m) :
    clearFactor K n * z ∈ space K n (width n m) := by
  apply controlledSpace hc (b := m + clearing n * (128 * 128^n)) _ (widthLower n m)
  intro hn
  have hz := right_ne_zero_of_mul hn
  have hs := (mem_riemannRochSpace_zsmul_ofPoint_iff hz).mp h
  constructor
  · unfold clearFactor
    rw [Place.ord_mul _ (pow_ne_zero _ branchNonzero) hz, Place.ord_pow, infinityBranch]
    push_cast
    linarith [hs.1]
  · intro Q hq
    unfold clearFactor
    rw [Q.ord_mul (pow_ne_zero _ branchNonzero) hz, Q.ord_pow]
    exact le_add_of_nonneg_right (hs.2 Q hq)

theorem clearedWord (m : ℕ) (a : Indices n (width n m)) :
    clearFactor K n * word K n (width n m) a ∈ sections hc n (m + slack n) := by
  let P := fullFieldInftyPlace K hc n
  have hn : clearFactor K n ≠ 0 := pow_ne_zero _ branchNonzero
  have hw : word K n (width n m) a ≠ 0 := wordNonzero _
  refine (mem_riemannRochSpace_zsmul_ofPoint_iff (mul_ne_zero hn hw)).mpr ⟨?_,?_⟩
  · have h := wordLower P a
    have h₁ : (a.1.val : ℤ) * 128^n + 2 * clearing n * (128 * 128^n : ℤ) ≤
        (m : ℤ) + slack n := by
      have hc' : a.1.val ≤ width n m := Nat.le_of_lt_succ a.1.isLt
      exact_mod_cast (add_le_add (Nat.mul_le_mul_right (128^n) hc')
        (le_refl (2 * clearing n * (128 * 128^n)))).trans (widthUpper n m)
    unfold P at h
    rw [ord_fullFieldInftyPlace_gen_zero, infinityBranch, abs_neg, abs_of_nonneg (by positivity)] at h
    push_cast at h
    rw [Place.ord_mul _ hn hw, clearFactor, Place.ord_pow, infinityBranch]
    push_cast
    linarith
  · intro Q hq
    have h := wordLower Q a
    rw [abs_of_nonneg (finiteBranch hc Q hq).1] at h
    have h0 := not_lt.mp (mt (eq_fullFieldInftyPlace_iff_ord_gen_zero_neg K hc n Q).mpr hq)
    rw [Q.ord_mul hn hw, clearFactor, Q.ord_pow]
    linarith [mul_nonneg (Nat.cast_nonneg a.1.val) h0]

theorem clearedSpace {m : ℕ} {z : fullField K 128 n} (h : z ∈ space K n (width n m)) :
    clearFactor K n * z ∈ sections hc n (m + slack n) := by
  unfold space at h
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,rfl⟩ := hz
    exact clearedWord hc m a
  | zero => simp
  | add x y _ _ ih jh =>
    rw [mul_add]
    exact Submodule.add_mem _ ih jh
  | smul c x _ ih =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c ih

theorem sectionTest (m : ℕ) (z : fullField K 128 n) :
    z ∈ sections hc n m ↔ clearFactor K n * z ^ exponent n ∈
      space K n (width n (exponent n * m)) := by
  constructor
  · intro h
    apply numerator hc
    have hh := pow_mem_riemannRochSpace_zsmul h (exponent n)
    unfold sections at *
    rw [smul_smul, ← Nat.cast_mul] at hh
    exact hh
  intro h
  by_cases hz : z = 0
  · rw [hz]; exact Submodule.zero_mem _
  have hc₀ : clearFactor K n ≠ 0 := pow_ne_zero _ branchNonzero
  have hz₀ : z ^ exponent n ≠ 0 := pow_ne_zero _ hz
  have he : (slack n : ℤ) < exponent n := by exact_mod_cast slackSmall n
  have ht : (0 : ℤ) ≤ exponent n := by positivity
  have hs := (mem_riemannRochSpace_zsmul_ofPoint_iff
    (mul_ne_zero hc₀ (mul_ne_zero hc₀ hz₀))).mp (clearedSpace hc h)
  refine (mem_riemannRochSpace_zsmul_ofPoint_iff hz).mpr ⟨?_,?_⟩
  · have h1 := hs.1
    rw [Place.ord_mul _ hc₀ (mul_ne_zero hc₀ hz₀), Place.ord_mul _ hc₀ hz₀, Place.ord_pow,
      clearFactor, Place.ord_pow, infinityBranch] at h1
    push_cast at h1
    by_contra! hu
    have hu' : (fullFieldInftyPlace K hc n).ord z ≤ -(m : ℤ) - 1 := by omega
    have hc' : (clearing n : ℤ) * (128 * 128 ^ n) ≥ 0 := by positivity
    linarith [mul_le_mul_of_nonneg_left hu' ht]
  · intro Q hq
    have h2 := hs.2 Q hq
    rw [Q.ord_mul hc₀ (mul_ne_zero hc₀ hz₀), Q.ord_mul hc₀ hz₀, Q.ord_pow,
      clearFactor, Q.ord_pow] at h2
    by_contra! hu
    have hu' : Q.ord z ≤ -1 := by omega
    have hc' := mul_le_mul_of_nonneg_left (finiteBranch hc Q hq).2 (Nat.cast_nonneg (clearing n))
    have hb : 2 * (clearing n : ℤ) * (128 * 128 ^ n) ≤ slack n := by
      unfold slack
      push_cast
      nlinarith [show (0 : ℤ) ≤ (clearing n : ℤ) * (128 * 128 ^ n) by positivity]
    linarith [mul_le_mul_of_nonneg_left hu' ht]

end SantaClaus.Tower
