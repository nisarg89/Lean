import Mathlib.Combinatorics.Matroid.Map
import BalancedFairDivision.Addendum.IdenticalItemsSmallRank

open scoped BigOperators

namespace BalancedFairDivision.Addendum.IdenticalDummyBasisLift

open IdenticalItemsSmallRank

variable {m d : ℕ}

/-- Keep the real items and identify all dummy copies with the original dummy. -/
def dummyProjection : Fin m ⊕ Fin d → Option (Fin m) :=
  Sum.elim some (fun _ => none)

private def chooseCopy (copy : Fin d) : Option (Fin m) → Fin m ⊕ Fin d
  | some item => Sum.inl item
  | none => Sum.inr copy

private theorem projection_chooseCopy (copy : Fin d) (item : Option (Fin m)) :
    dummyProjection (chooseCopy copy item) = item := by
  cases item <;> rfl

/-- Keep each real coordinate and distribute the dummy coordinate equally. -/
noncomputable def splitWeights (d : ℕ) :
    (Option (Fin m) → ℝ) →ₗ[ℝ] (Fin m ⊕ Fin d → ℝ) where
  toFun weight := Sum.elim (fun item => weight (some item)) (fun _ => weight none / d)
  map_add' x y := by
    funext item
    cases item <;> simp [add_div]
  map_smul' c x := by
    funext item
    cases item <;> simp [mul_div_assoc]

private theorem isBase_chooseCopy {N : Matroid (Option (Fin m))} {base : Set (Option (Fin m))}
    (hb : N.IsBase base) (copy : Fin d) :
    (N.comapOn Set.univ dummyProjection).IsBase (chooseCopy copy '' base) := by
  have surj : Set.SurjOn (dummyProjection (m := m) (d := d)) Set.univ N.E :=
    fun item _ => ⟨chooseCopy copy item, Set.mem_univ _, projection_chooseCopy copy item⟩
  refine (Matroid.comapOn_isBase_iff_of_surjOn surj).mpr ⟨?_, ?_, Set.subset_univ _⟩
  · rwa [Set.image_image, show (fun item => dummyProjection (chooseCopy copy item)) = id from
      funext (projection_chooseCopy copy), Set.image_id]
  · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hij
    exact congrArg (chooseCopy copy) (by simpa only [projection_chooseCopy] using hij)

private theorem split_indicator_mem_basisPolytope (hd : 0 < d)
    {N : Matroid (Option (Fin m))} {base : Set (Option (Fin m))} (hb : N.IsBase base) :
    splitWeights d (basisIndicator base) ∈ basisPolytope (N.comapOn Set.univ dummyProjection) := by
  classical
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine mem_convexHull_of_exists_fintype (ι := Fin d) (fun _ => (d : ℝ)⁻¹)
    (fun copy => basisIndicator (chooseCopy copy '' base)) (fun _ => inv_nonneg.mpr (by positivity))
    (by simp [hdR]) (fun copy => ⟨_, isBase_chooseCopy hb copy, rfl⟩) ?_
  funext item
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases item with
  | inl item =>
    have hmem (copy : Fin d) : Sum.inl item ∈ chooseCopy copy '' base ↔ some item ∈ base := by
      constructor
      · rintro ⟨source, hsource, heq⟩
        have heq' := congrArg dummyProjection heq
        rw [projection_chooseCopy] at heq'
        change source = some item at heq'
        exact heq' ▸ hsource
      · exact fun h => ⟨some item, h, rfl⟩
    change (∑ copy : Fin d, (d : ℝ)⁻¹ * basisIndicator (chooseCopy copy '' base) (Sum.inl item)) =
      basisIndicator base (some item)
    simp [basisIndicator, hmem, hdR]
  | inr item =>
    have hmem (copy : Fin d) : Sum.inr item ∈ chooseCopy copy '' base ↔
        item = copy ∧ none ∈ base := by
      constructor
      · rintro ⟨source, hsource, heq⟩
        cases source with
        | none => exact ⟨(Sum.inr.inj heq).symm, hsource⟩
        | some _ => cases heq
      · rintro ⟨rfl, h⟩
        exact ⟨none, h, rfl⟩
    change (∑ copy : Fin d, (d : ℝ)⁻¹ * basisIndicator (chooseCopy copy '' base) (Sum.inr item)) =
      basisIndicator base none / d
    by_cases h : none ∈ base <;> simp [basisIndicator, hmem, h, div_eq_mul_inv]

/-- Splitting the dummy coordinate evenly lifts a point of the basis polytope to the
basis polytope of the parallel-copy matroid. -/
theorem mem_basisPolytope_comapOn (hd : 0 < d) {N : Matroid (Option (Fin m))}
    {weight : Option (Fin m) → ℝ} (hw : weight ∈ basisPolytope N) :
    splitWeights d weight ∈ basisPolytope (N.comapOn Set.univ dummyProjection) := by
  have hImage : splitWeights d weight ∈ convexHull ℝ (splitWeights d '' basisIndicators N) := by
    rw [← LinearMap.image_convexHull]
    exact ⟨weight, hw, rfl⟩
  refine convexHull_min ?_ (convex_convexHull ℝ _) hImage
  rintro _ ⟨_, ⟨base, hb, rfl⟩, rfl⟩
  exact split_indicator_mem_basisPolytope hd hb

end BalancedFairDivision.Addendum.IdenticalDummyBasisLift
