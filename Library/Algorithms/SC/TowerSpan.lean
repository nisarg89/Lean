module

public import Algorithms.SC.TowerDescent
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Polynomial numerators of bounded degree contain all scaled one-point sections. -/
public section
noncomputable section
namespace SantaClaus.Tower
open FunctionField.GarciaStichtenoth TauCeti TauCeti.AlgebraicGeometry Polynomial

abbrev Indices (n d : ℕ) := Fin (d+1) × (Fin n → Fin 128)

@[expose] def word (K : Type*) [Field K] (n d : ℕ) (a : Indices n d) : fullField K 128 n :=
  gen K 128 n 0 ^ a.1.val * ∏ i : Fin n, gen K 128 n i.succ ^ (a.2 i).val

@[expose] def space (K : Type*) [Field K] (n d : ℕ) : Submodule K (fullField K 128 n) :=
  Submodule.span K (Set.range (word K n d))

variable {K : Type*} [Field K] {n d : ℕ}

theorem extendWord (a : Indices n d) (k : Fin 128) :
    algebraMap (fullField K 128 n) (fullField K 128 (n+1)) (word K n d a) *
      gen K 128 (n+1) (Fin.last (n+1)) ^ k.val =
      word K (n+1) d (a.1, Fin.snoc a.2 k) := by
  unfold word
  rw [map_mul, map_pow, gen_castSucc, map_prod, Fin.prod_univ_castSucc (n := n)]
  simp only [map_pow, gen_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ← mul_assoc]
  rfl

theorem extendSpace {x : fullField K 128 n} (hx : x ∈ space K n d) (k : ℕ) (hk : k ≤ 127) :
    algebraMap (fullField K 128 n) (fullField K 128 (n+1)) x *
      gen K 128 (n+1) (Fin.last (n+1)) ^ k ∈ space K (n+1) d := by
  unfold space at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a,rfl⟩ := h
    exact Submodule.subset_span ⟨_,(extendWord (K := K) a ⟨k,by omega⟩).symm⟩
  | zero => simp
  | add x y _ _ ih jh =>
    rw [map_add, add_mul]
    exact Submodule.add_mem _ ih jh
  | smul c x _ ih =>
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_assoc,
      ← Algebra.smul_def]
    exact Submodule.smul_mem _ c ih

variable [Fintype K] (hc : Fintype.card K = 128^2)

theorem baseSpace {b : ℕ} {z : fullField K 128 0}
    (hz : Controlled hc 0 b z) (hb : b ≤ d) : z ∈ space K 0 d := by
  let P := fullFieldInftyPlace K hc 0
  let x := gen K 128 0 0
  let D : Divisor K (fullField K 128 0) := (d : ℤ) • WeilDivisor.ofPoint P
  have hF := fullField_isFunctionField K hc 0
  let _ := finiteDimensional_riemannRochSpace hF D
  have hP : P.degree = 1 := degree_fullFieldInftyPlace K hc 0
  have hx : P.ord x = -1 := by
    simp [P,x,ord_fullFieldInftyPlace_gen_zero K hc 0]
  have htr := P.transcendental_of_ord_ne_zero (show P.ord x ≠ 0 by omega)
  have hLI : LinearIndependent K (fun i : Fin (d+1) => x ^ i.val) := by
    have h := (basisMonomials K).linearIndependent.map'
      (aeval (R := K) x).toLinearMap
      (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp htr))
    have hh := h.comp (Fin.val : Fin (d+1) → ℕ) Fin.val_injective
    simpa only [Function.comp_def, coe_basisMonomials, monomial_one_right_eq_X_pow,
      AlgHom.toLinearMap_apply, map_pow, aeval_X] using hh
  have hr : Submodule.span K (Set.range (fun i : Fin (d+1) => x ^ i.val)) =
      riemannRochSpace D := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine (mem_riemannRochSpace_zsmul_ofPoint_iff (pow_ne_zero _ (genNonzero _))).mpr ?_
      constructor
      · rw [P.ord_pow,hx]; omega
      · intro Q hq
        have he := not_lt.mp (mt (eq_fullFieldInftyPlace_iff_ord_gen_zero_neg K hc 0 Q).mpr hq)
        rw [Q.ord_pow]
        exact mul_nonneg (by positivity) he
    · rw [finrank_span_eq_card hLI, Fintype.card_fin, ← Divisor.dim_def D]
      have hd : 0 ≤ D := smul_nonneg (Nat.cast_nonneg d) (WeilDivisor.ofPoint_nonneg _)
      have hdim := Divisor.dim_le_degree_posPart_add_one hF (fullField_isIntegrallyClosedIn K hc 0) D
      rw [posPart_of_nonneg hd] at hdim
      have he : Divisor.degree D = d := by
        unfold D
        rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP, Nat.cast_one, mul_one]
      omega
  have hsub : riemannRochSpace D ≤ space K 0 d := by
    rw [← hr]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨(i,Fin.elim0),by simp [word,x]⟩
  apply hsub
  by_cases hz0 : z = 0
  · rw [hz0]; exact Submodule.zero_mem _
  obtain ⟨h1,h2⟩ := hz hz0
  refine (mem_riemannRochSpace_zsmul_ofPoint_iff hz0).mpr ⟨?_,fun Q hq => ?_⟩
  · exact le_trans (by omega : -(d : ℤ) ≤ -(b : ℤ)) h1
  · exact (mul_nonneg (Nat.cast_nonneg _) (finiteBranch hc Q hq).1).trans (h2 Q hq)

theorem controlledSpace {b : ℕ} {z : fullField K 128 n}
    (hz : Controlled hc n b z) (hb : b ≤ d * 128^n) : z ∈ space K n d := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero,mul_one] at hb
    exact baseSpace hc hz hb
  | succ n ih =>
    let _ := fullField_finiteDimensional_succ K hc n
    let _ := stepGalois hc n
    have he : (b+127)/128 ≤ d * 128 ^ n := by
      rw [pow_succ, ← mul_assoc] at hb
      omega
    let y := gen K 128 (n+1) (Fin.last (n+1))
    have hm (i : ℕ) (hi : i ≤ 127) := ih (traceControlled hc hz i hi) he
    rw [traceExpansion y z (adjoin_gen_eq_top K 128 n) (stepRoot hc n)]
    apply Submodule.add_mem
    · simpa using extendSpace (hm 0 (by decide)) 0 (by decide)
    · apply Submodule.sum_mem
      intro i hi
      rw [mul_comm _ (↑(Nat.choose 127 i) : fullField K 128 (n+1)), ← nsmul_eq_mul]
      exact Submodule.smul_of_tower_mem _ _ (extendSpace (hm i (by have := Finset.mem_range.mp hi; omega))
        (127-i) (by omega))

end SantaClaus.Tower
