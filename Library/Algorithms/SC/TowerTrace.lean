module

public import Algorithms.SC.TowerOrder
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Map
import all PaperLib.FieldTheory.FunctionField.GarciaStichtenothTower

/-! Interpolation by conjugates and a simultaneous order bound for their sum. -/
public section
noncomputable section
namespace SantaClaus.Tower
open FunctionField.GarciaStichtenoth TauCeti Polynomial

section
variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

theorem traceExpansion (y z : L) (hy : IntermediateField.adjoin F {y} = ⊤)
    (h : ∀ σ : L ≃ₐ[F] L, (y - σ y) ^ 128 + (y - σ y) = 0) :
    z = algebraMap F L (Algebra.trace F L z) +
      ∑ i ∈ Finset.range 128, algebraMap F L (Algebra.trace F L (z * (-y)^i)) *
        y^(127-i) * (↑(Nat.choose 127 i) : L) := by
  classical
  have key (σ : L ≃ₐ[F] L) (hne : σ ≠ 1) : 1 + (y - σ y) ^ 127 = 0 := by
    have hz : y - σ y ≠ 0 := by
      intro he
      apply hne
      apply AlgEquiv.coe_toAlgHom_injective
      apply (PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite F y) hy).algHom_ext
      rw [PowerBasis.ofAdjoinSimpleEqTop_gen]
      exact (sub_eq_zero.mp he).symm
    have hh := h σ
    rw [show 128 = 127 + 1 by rfl, pow_succ] at hh
    apply (mul_eq_zero.mp (show (1 + (y - σ y) ^ 127) * (y - σ y) = 0 from ?_)).resolve_right hz
    rw [add_mul, one_mul, add_comm]
    exact hh
  calc
    z = ∑ σ : L ≃ₐ[F] L, σ z * (1 + (y - σ y)^127) := by
      rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
      · simp
      · intro σ _ hσ
        rw [key σ hσ, mul_zero]
    _ = _ := by
      simp only [trace_eq_sum_automorphisms, mul_add, mul_one, Finset.sum_add_distrib]
      congr 1
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.range 128)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [sub_eq_neg_add, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, map_neg]
      ring

private theorem ordSum {K : Type*} [Field K] [Algebra K L] (Q : Place K L)
    {ι : Type*} (s : Finset ι) (f : ι → L) {a : ℤ} (h : ∀ i, f i ≠ 0 → a ≤ Q.ord (f i))
    (hne : ∑ i ∈ s, f i ≠ 0) : a ≤ Q.ord (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hne ⊢
    by_cases hz : f i = 0
    · rw [hz, zero_add] at hne ⊢
      exact ih hne
    by_cases hz' : ∑ j ∈ s, f j = 0
    · rw [hz', add_zero]
      exact h i hz
    exact (le_min (h i hz) (ih hz')).trans (Q.min_ord_le_ord_add hne)

theorem ordTrace {K : Type*} [Field K] [Algebra K L] [Algebra K F] [IsScalarTower K F L]
    (Q : Place K L) {a : ℤ} {z : L} (hne : Algebra.trace F L z ≠ 0)
    (h : ∀ σ : L ≃ₐ[F] L, z ≠ 0 → a ≤ (Q.map (σ.restrictScalars K).symm).ord z) :
    a ≤ Q.ord (algebraMap F L (Algebra.trace F L z)) := by
  have ht : algebraMap F L (Algebra.trace F L z) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F L).injective).mpr hne
  rw [trace_eq_sum_automorphisms] at ht ⊢
  refine ordSum Q _ _ ?_ ht
  intro σ hσ
  have he := h σ (by intro h0; rw [h0, map_zero] at hσ; contradiction)
  rw [Place.ord_map] at he
  exact he

end

variable {K : Type*} [Field K] [Fintype K] (hc : Fintype.card K = 128^2)

include hc in
theorem stepGalois (n : ℕ) :
    let _ := fullFieldAlgebra (K := K) (r := 128) (Nat.le_succ n)
    IsGalois (fullField K 128 n) (fullField K 128 (n+1)) := by
  classical
  dsimp only
  let _ := fullFieldAlgebra (K := K) (r := 128) (Nat.le_succ n)
  let V := fullFieldTraceKernel K hc n
  let _ : Fintype V := Fintype.ofEquiv _ (fullFieldTraceKernelEquiv K hc n)
  exact V.isGalois_of_aeval_additivePolynomial_eq
    (aeval_additivePolynomial_fullFieldTraceKernel K hc n) (adjoin_gen_eq_top K 128 n)

include hc in
theorem stepRoot (n : ℕ) :
    let _ := fullFieldAlgebra (K := K) (r := 128) (Nat.le_succ n)
    let y := gen K 128 (n+1) (Fin.last (n+1))
    ∀ σ : fullField K 128 (n+1) ≃ₐ[fullField K 128 n] fullField K 128 (n+1),
      (y - σ y) ^ 128 + (y - σ y) = 0 := by
  classical
  let _ := fullFieldAlgebra (K := K) (r := 128) (Nat.le_succ n)
  let V := fullFieldTraceKernel K hc n
  let _ : Fintype V := Fintype.ofEquiv _ (fullFieldTraceKernelEquiv K hc n)
  have hy := aeval_additivePolynomial_fullFieldTraceKernel K hc n
  dsimp only at hy
  intro _ y σ
  have hh : aeval (y - σ y) V.additivePolynomial = 0 := by
    rw [AddSubgroup.aeval_additivePolynomial_sub, aeval_algHom_apply, hy, AlgEquiv.commutes, sub_self]
  rw [additivePolynomial_fullFieldTraceKernel, map_add, map_pow, aeval_X] at hh
  exact hh

end SantaClaus.Tower
