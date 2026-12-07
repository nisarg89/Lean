import EconCSLib.Math.LinearProgramming.StrongDuality
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite-index LP strong duality over an ordered field

The vendored EconCSLib theorem is already polymorphic over linearly ordered
fields, including `ℚ`; the existing `FiniteLP` convenience wrapper chose `ℝ`.
This reindexing wrapper retains the coefficient field. It is used for the
rational signed-slot LP so no separate real-to-rational dual extraction is
required.

Compiled with a focused standard-axiom audit (2026-10-31).
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- EconCSLib strong duality with arbitrary finite row and variable indices
and coefficients in any linearly ordered field. -/
theorem lp_strong_duality_finite_field
    {𝕜 I J : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : I → J → 𝕜) (b : I → 𝕜) (c : J → 𝕜) (d : 𝕜)
    (hfeas : ∃ x : J → 𝕜,
      (∀ i, b i ≤ ∑ j : J, A i j * x j) ∧ (∀ j, 0 ≤ x j))
    (hbound : ∀ x : J → 𝕜,
      (∀ i, b i ≤ ∑ j : J, A i j * x j) →
      (∀ j, 0 ≤ x j) → d ≤ ∑ j : J, c j * x j) :
    ∃ u : I → 𝕜, (∀ i, 0 ≤ u i) ∧
      (∀ j : J, ∑ i : I, u i * A i j ≤ c j) ∧
      d ≤ ∑ i : I, u i * b i := by
  classical
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let Af : I → Fin (Fintype.card J) → 𝕜 := fun i k => A i (e.symm k)
  let cf : Fin (Fintype.card J) → 𝕜 := fun k => c (e.symm k)
  have hsum (f : J → 𝕜) :
      (∑ k : Fin (Fintype.card J), f (e.symm k)) =
        ∑ j : J, f j := e.symm.sum_comp f
  have hfeas' : EconCSLib.LinearProgramming.PrimalFeasible Af b := by
    obtain ⟨x, hx, hnonneg⟩ := hfeas
    refine ⟨fun k => x (e.symm k), ?_, ?_⟩
    · intro i
      change b i ≤ ∑ k : Fin (Fintype.card J),
        A i (e.symm k) * x (e.symm k)
      rw [hsum (fun j => A i j * x j)]
      exact hx i
    · intro k
      exact hnonneg (e.symm k)
  have hbound' : ∀ z : Fin (Fintype.card J) → 𝕜,
      (∀ i, b i ≤ ∑ k, Af i k * z k) →
      (∀ k, 0 ≤ z k) → d ≤ ∑ k, cf k * z k := by
    intro z hz hnonneg
    let x : J → 𝕜 := fun j => z (e j)
    have hzrew (k : Fin (Fintype.card J)) : z k = x (e.symm k) := by
      simp [x]
    have hx (i : I) : b i ≤ ∑ j : J, A i j * x j := by
      have hi := hz i
      change b i ≤ ∑ k : Fin (Fintype.card J),
        A i (e.symm k) * z k at hi
      simp_rw [hzrew] at hi
      rw [hsum (fun j => A i j * x j)] at hi
      exact hi
    have hcost : (∑ k : Fin (Fintype.card J), cf k * z k) =
        ∑ j : J, c j * x j := by
      change (∑ k : Fin (Fintype.card J), c (e.symm k) * z k) = _
      simp_rw [hzrew]
      exact hsum (fun j => c j * x j)
    rw [hcost]
    exact hbound x hx (fun j => hnonneg (e j))
  obtain ⟨u, ⟨hu, hcol⟩, hval⟩ :=
    EconCSLib.LinearProgramming.lp_strong_duality Af b cf d hfeas' hbound'
  refine ⟨u, hu, ?_, hval⟩
  intro j
  have h := hcol (e j)
  simpa [Af, cf] using h


/-- Finite-index weak duality over the same ordered field. This typed form
avoids repeatedly reindexing a rational flow LP through `Fin`. -/
theorem lp_weak_duality_finite_field
    {𝕜 I J : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : I → J → 𝕜) (b : I → 𝕜) (c : J → 𝕜)
    (x : J → 𝕜) (u : I → 𝕜)
    (hx : (∀ i, b i ≤ ∑ j : J, A i j * x j) ∧ (∀ j, 0 ≤ x j))
    (hu : (∀ i, 0 ≤ u i) ∧
      (∀ j : J, ∑ i : I, u i * A i j ≤ c j)) :
    (∑ i : I, u i * b i) ≤ ∑ j : J, c j * x j := by
  calc
    (∑ i : I, u i * b i) ≤
        ∑ i : I, u i * (∑ j : J, A i j * x j) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hx.1 i) (hu.1 i)
    _ = ∑ j : J, (∑ i : I, u i * A i j) * x j := by
      have h1 :
          (∑ i : I, u i * ∑ j : J, A i j * x j) =
            ∑ i : I, ∑ j : J, u i * (A i j * x j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      have h2 :
          (∑ i : I, ∑ j : J, u i * (A i j * x j)) =
            ∑ j : J, ∑ i : I, u i * (A i j * x j) := Finset.sum_comm
      have h3 :
          (∑ j : J, ∑ i : I, u i * (A i j * x j)) =
            ∑ j : J, (∑ i : I, u i * A i j) * x j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h1, h2, h3]
    _ ≤ ∑ j : J, c j * x j := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (hu.2 j) (hx.2 j)

end FairDivision.Optimization
