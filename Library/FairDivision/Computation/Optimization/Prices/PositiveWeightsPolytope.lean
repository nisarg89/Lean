import FairDivision.Computation.Optimization.Prices.PositiveWeightsFiniteAlternative

/-!
# Strictly positive supporting weights at Pareto points of finite polytopes

This applies the finite linear alternative to the vertex directions of a
polytope.  The key geometric step normalizes a nonnegative conic direction
into a convex combination of the Pareto point and the vertices.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Set

/-- The coordinatewise Pareto condition, stated using a positive sum to
exclude equality of all coordinates. -/
def ParetoMaximalAt {n : ℕ} (U : Set (Fin n → ℝ)) (u : Fin n → ℝ) : Prop :=
  u ∈ U ∧ ∀ z ∈ U, (∀ i, u i ≤ z i) →
    (∑ i : Fin n, (z i - u i)) ≤ 0

private theorem weightedSum_isLinearMap {n : ℕ} (α : Fin n → ℝ) :
    IsLinearMap ℝ (fun x : Fin n → ℝ => ∑ i : Fin n, α i * x i) := by
  constructor
  · intro x y
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro c x
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- A nonzero nonnegative conic combination of directions from a point to
polytope vertices produces a point of the polytope which Pareto-dominates
the original point. -/
theorem no_nonnegative_vertex_conic_direction_of_pareto
    {n : ℕ} {J : Type*} [Fintype J]
    (p : J → Fin n → ℝ) (u : Fin n → ℝ)
    (hpareto : ParetoMaximalAt (convexHull ℝ (range p)) u)
    (coeff : J → ℝ) (hcoeff : ∀ j, 0 ≤ coeff j)
    (hd : ∀ i, 0 ≤ ∑ j : J, coeff j * (p j i - u i)) :
    (∑ i : Fin n, ∑ j : J, coeff j * (p j i - u i)) ≤ 0 := by
  classical
  let L : ℝ := ∑ j : J, coeff j
  have hL : 0 ≤ L := Finset.sum_nonneg (fun j _ => hcoeff j)
  let t : ℝ := (1 + L)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith)
  have htnorm : t * (1 + L) = 1 := by
    dsimp [t]
    exact inv_mul_cancel₀ (ne_of_gt (by linarith : 0 < 1 + L))
  let w : Option J → ℝ
    | none => t
    | some j => t * coeff j
  let v : Option J → Fin n → ℝ
    | none => u
    | some j => p j
  let z : Fin n → ℝ := ∑ q : Option J, w q • v q
  have hw_nonneg (q : Option J) : 0 ≤ w q := by
    cases q with
    | none => exact le_of_lt ht
    | some j => exact mul_nonneg (le_of_lt ht) (hcoeff j)
  have hw_sum : (∑ q : Option J, w q) = 1 := by
    simp only [Fintype.sum_option]
    change t + ∑ j : J, t * coeff j = 1
    rw [← Finset.mul_sum]
    change t + t * L = 1
    nlinarith [htnorm]
  have hv_mem (q : Option J) : v q ∈ convexHull ℝ (range p) := by
    cases q with
    | none => exact hpareto.1
    | some j => exact subset_convexHull ℝ (range p) (mem_range_self j)
  have hz_mem : z ∈ convexHull ℝ (range p) := by
    exact (convex_convexHull ℝ (range p)).sum_mem
      (fun q _ => hw_nonneg q) (by simpa using hw_sum)
      (fun q _ => hv_mem q)
  have hz_coord (i : Fin n) :
      z i = t * u i + ∑ j : J, t * coeff j * p j i := by
    simp [z, w, v, Fintype.sum_option, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  have hd_coord (i : Fin n) :
      z i - u i = t * (∑ j : J, coeff j * (p j i - u i)) := by
    rw [hz_coord]
    have hsum :
        (∑ j : J, t * coeff j * p j i) =
          t * ∑ j : J, coeff j * p j i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    have hdiff :
        (∑ j : J, coeff j * (p j i - u i)) =
          (∑ j : J, coeff j * p j i) - L * u i := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    rw [hdiff]
    nlinarith [congrArg (fun r : ℝ => r * u i) htnorm]
  have hdom (i : Fin n) : u i ≤ z i := by
    rw [← sub_nonneg, hd_coord]
    exact mul_nonneg (le_of_lt ht) (hd i)
  have hpareto_z := hpareto.2 z hz_mem hdom
  have hsumdiff :
      (∑ i : Fin n, (z i - u i)) =
        t * (∑ i : Fin n, ∑ j : J, coeff j * (p j i - u i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact hd_coord i
  by_contra h
  have hpos : 0 < ∑ i : Fin n, ∑ j : J, coeff j * (p j i - u i) :=
    lt_of_not_ge h
  have hzpos : 0 < ∑ i : Fin n, (z i - u i) := by
    rw [hsumdiff]
    exact mul_pos ht hpos
  exact (not_lt_of_ge hpareto_z) hzpos


/-- Every Pareto-maximal point of the convex hull of finitely many points
maximizes a linear functional with strictly positive coordinates. -/
theorem exists_strictly_positive_supporting_weights
    {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → Fin n → ℝ) (u : Fin n → ℝ)
    (hpareto : ParetoMaximalAt (convexHull ℝ (range p)) u) :
    ∃ α : Fin n → ℝ,
      (∀ i, 0 < α i) ∧
      ∀ z ∈ convexHull ℝ (range p),
        (∑ i : Fin n, α i * z i) ≤
          ∑ i : Fin n, α i * u i := by
  classical
  let d : J → Fin n → ℝ := fun j i => p j i - u i
  obtain ⟨α, hα_pos, hα_vert⟩ :=
    exists_positive_weights_of_no_nonnegative_conic_direction d
      (fun coeff hcoeff hd =>
        no_nonnegative_vertex_conic_direction_of_pareto p u hpareto coeff hcoeff hd)
  refine ⟨α, hα_pos, ?_⟩
  let H : Set (Fin n → ℝ) :=
    {z | (∑ i : Fin n, α i * z i) ≤ ∑ i : Fin n, α i * u i}
  have hvertices : range p ⊆ H := by
    rintro z ⟨j, rfl⟩
    change (∑ i : Fin n, α i * p j i) ≤ ∑ i : Fin n, α i * u i
    have hj := hα_vert j
    dsimp [d] at hj
    have hdiff :
        (∑ i : Fin n, α i * (p j i - u i)) =
          (∑ i : Fin n, α i * p j i) -
            ∑ i : Fin n, α i * u i := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hdiff] at hj
    linarith
  have hH_convex : Convex ℝ H := by
    exact convex_halfSpace_le (weightedSum_isLinearMap α) _
  exact fun z hz => convexHull_min hvertices hH_convex hz

end FairDivision.Optimization
