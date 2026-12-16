module

public import Algorithms.SC.TowerKernel
public import Algorithms.SC.TowerColumns
import all Algorithms.SC.TowerOrder
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Algebra

/-! The finite system of linear equations for a section of a supplied pole order. -/
public section
noncomputable section
namespace SantaClaus.Tower
open FunctionField.GarciaStichtenoth TauCeti TauCeti.AlgebraicGeometry

abbrev Variables (n m : ℕ) := Columns n (width n m) (width n (exponent n*m))

variable {K : Type*} [Field K] {n m : ℕ}

@[expose] def combine {d : ℕ} (u : Indices n d → K) :=
  ∑ i, u i • word K n d i

@[expose] def equation {R : Type*} [CommRing R] [Algebra K R]
    (x : Fin (n+1) → R) (v : Variables n m → K) :=
  ∑ i, algebraMap K R (v i) * comparison (clearing n) (exponent n) x i

theorem mapEquation {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →+* S) (hf : ∀ c, f (algebraMap K R c) = algebraMap K S c)
    (x : Fin (n+1) → R) (v : Variables n m → K) :
    f (equation x v) = equation (fun i => f (x i)) v := by
  simp only [equation,map_sum,map_mul,hf,mapComparison]

theorem denominatorGen (K : Type*) [Field K] (n : ℕ) :
    denominator (clearing n) (gen K 128 n) = clearFactor K n := by
  rfl

variable [Fintype K] (hc : Fintype.card K = 128^2)

private theorem sectionsPow {x : fullField K 128 n} (hx : x ∈ sections hc n m) (r : ℕ) :
    x ^ r ∈ sections hc n (r*m) := by
  have he := pow_mem_riemannRochSpace_zsmul hx r
  unfold sections at *
  rw [smul_smul, ← Nat.cast_mul] at he
  exact he

private theorem sectionsProduct {x y : fullField K 128 n} {b k : ℕ}
    (hx : x ∈ sections hc n m) (hy : y ∈ sections hc n b) (h : m + b ≤ k) :
    x*y ∈ sections hc n k := by
  refine riemannRochSpace_mono ?_ (mul_mem_riemannRochSpace_add hx hy)
  intro Q
  change WeilDivisor.coeff _ Q ≤ WeilDivisor.coeff _ Q
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h)
    (WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg _) Q)

theorem clearSection (n : ℕ) :
    clearFactor K n ∈ sections hc n (clearing n * (128 * 128^n)) := by
  apply sectionsPow hc _ (clearing n)
  refine (mem_riemannRochSpace_zsmul_ofPoint_iff branchNonzero).mpr ⟨?_,?_⟩
  · rw [infinityBranch]
    push_cast
    exact le_rfl
  · exact fun Q hq => (finiteBranch hc Q hq).1

theorem equationBound (v : Variables n m → K) :
    equation (gen K 128 n) v ∈ sections hc n (exponent n * (m + slack n)) := by
  apply Submodule.sum_mem
  intro j _
  rw [← Algebra.smul_def]
  apply Submodule.smul_mem
  cases j with
  | inl a =>
    rw [comparison, denominatorGen]
    exact sectionsPow hc (clearedWord hc m a) _
  | inr b =>
    rw [comparison, denominatorGen]
    apply Submodule.neg_mem
    refine sectionsProduct hc (sectionsPow hc (clearSection hc n) _)
      (clearedWord hc (exponent n*m) b) ?_
    have ht : 0 < exponent n := by unfold exponent; positivity
    have h1 : 2 * (clearing n * (128 * 128^n)) ≤ slack n := by
      unfold slack
      rw [mul_assoc 3]
      exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)).trans (Nat.le_add_left _ _)
    have h2 := Nat.mul_le_mul_left (exponent n - 1) h1
    have h3 : (exponent n - 1) * slack n + slack n = exponent n * slack n := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht]
    nlinarith

variable [CharP K 2]

include hc in
theorem equationValue (v : Variables n m → K) :
    let C := clearFactor K n
    let T := exponent n
    equation (gen K 128 n) v =
      (C * combine (v ∘ Sum.inl)) ^ T -
        C ^ (2*(T-1)) * (C * combine (v ∘ Sum.inr)) := by
  intro C T
  have hT : T = 2 ^ (14 * (2*(n+1))) := by
    rw [pow_mul 2, show (2:ℕ)^14 = 16384 by decide]
    exact exponentPow n
  let _ : CharP (fullField K 128 n) 2 :=
    charP_of_injective_ringHom (algebraMap K (fullField K 128 n)).injective 2
  have hsum {ι : Type} [Fintype ι] (f : ι → fullField K 128 n) :
      (∑ i, f i)^T = ∑ i, f i^T := by
    rw [hT,sum_pow_char_pow]
  have hfix (x : K) : (algebraMap K (fullField K 128 n) x)^T =
      algebraMap K (fullField K 128 n) x := by
    rw [← map_pow, show T = Fintype.card K ^ (2*(n+1)) by rw [hc]; exact exponentPow n,
      FiniteField.pow_card_pow]
  rw [equation, Fintype.sum_sum_type, sub_eq_add_neg]
  congr 1
  · rw [combine,Finset.mul_sum,hsum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [comparison,Function.comp_apply,denominatorGen,Algebra.smul_def]
    rw [mul_left_comm C,mul_pow (algebraMap K _ _),hfix]
    rfl
  · rw [combine, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [comparison, Function.comp_apply, denominatorGen, Algebra.smul_def, mul_neg]
    change -(algebraMap _ _ _ * (C ^ (2*(T-1)) * (C * word K n _ i))) = _
    ring

include hc in
theorem equationZero (v : Variables n m → K) (z : fullField K 128 n)
    (hz : combine (v ∘ Sum.inl) = clearFactor K n * z) :
    equation (gen K 128 n) v = 0 ↔
      combine (v ∘ Sum.inr) = clearFactor K n * z ^ exponent n := by
  let C := clearFactor K n
  let T := exponent n
  have hC : C ≠ 0 := pow_ne_zero _ branchNonzero
  have hT : 0 < T := by unfold T exponent; positivity
  have he : (C * (C * z))^T = C^(2*(T-1)) * (C * (C * z^T)) := by
    rw [← mul_assoc, ← pow_two, mul_pow, ← pow_mul, ← mul_assoc C C, ← pow_two,
      ← mul_assoc, ← pow_add, show 2*(T-1)+2 = 2*T by omega]
  rw [equationValue hc,hz,he,sub_eq_zero,mul_right_inj' (pow_ne_zero _ hC),
    mul_right_inj' hC,eq_comm]

theorem systemSection (m : ℕ) (z : fullField K 128 n) :
    z ∈ sections hc n m ↔ ∃ v : Variables n m → K, equation (gen K 128 n) v = 0 ∧
      combine (v ∘ Sum.inl) = clearFactor K n * z := by
  constructor
  · intro hz
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (numerator hc hz)
    obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp ((sectionTest hc m z).mp hz)
    let v : Variables n m → K := Sum.elim u w
    exact ⟨v,(equationZero hc v z hu).mpr hw,hu⟩
  rintro ⟨v,he,hv⟩
  apply (sectionTest hc m z).mpr
  exact (Submodule.mem_span_range_iff_exists_fun K).mpr
    ⟨v ∘ Sum.inr, (equationZero hc v z hv).mp he⟩

end SantaClaus.Tower
