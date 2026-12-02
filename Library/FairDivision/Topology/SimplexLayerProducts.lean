import Mathlib

/-! Finite probability products and interpolation of two probability layers. -/

set_option autoImplicit false

namespace FairDivision.Topology.SimplexLayerProducts

open scoped BigOperators

/-- A finite probability vector. -/
abbrev Weights (V : Type*) [Fintype V] :=
  {w : V → ℝ // (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1}

private theorem continuous_weight_coordinate {X V : Type*} [TopologicalSpace X]
    [Fintype V] (weights : C(X, Weights V)) (v : V) :
    Continuous (fun x => (weights x).1 v) :=
  (continuous_apply v).comp (continuous_subtype_val.comp weights.continuous)

/-- The product distribution on two independent weights. -/
def productWeights {A : Type*} [Fintype A] (left right : Weights A) : Weights (A × A) := by
  refine ⟨fun pair => left.1 pair.1 * right.1 pair.2, ?_, ?_⟩
  · intro pair
    exact mul_nonneg (left.2.1 pair.1) (right.2.1 pair.2)
  · rw [Fintype.sum_prod_type]
    calc
      _ = ∑ a, left.1 a * ∑ b, right.1 b := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
      _ = (∑ a, left.1 a) * (∑ b, right.1 b) := by rw [← Finset.sum_mul]
      _ = 1 := by rw [left.2.2, right.2.2]; norm_num
/-- Continuous product weighting on the two child parameter spaces. -/
def productWeightsMap {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Fintype A] (left : C(X, Weights A)) (right : C(Y, Weights A)) :
    C(X × Y, Weights (A × A)) where
  toFun point := productWeights (left point.1) (right point.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    rintro ⟨first, second⟩
    exact ((continuous_weight_coordinate left first).comp continuous_fst).mul
      ((continuous_weight_coordinate right second).comp continuous_snd)

/-- The parent exchange swaps the two child choices and changes stock layers. -/
def parentSwapIndex {A : Type*} : Equiv.Perm (Sum (A × A) (A × A)) where
  toFun
    | .inl pair => .inr (pair.2, pair.1)
    | .inr pair => .inl (pair.2, pair.1)
  invFun
    | .inl pair => .inr (pair.2, pair.1)
    | .inr pair => .inl (pair.2, pair.1)
  left_inv := by
    intro label
    cases label with
    | inl pair => cases pair with | mk first second => rfl
    | inr pair => cases pair with | mk first second => rfl
  right_inv := by
    intro label
    cases label with
    | inl pair => cases pair with | mk first second => rfl
    | inr pair => cases pair with | mk first second => rfl

def layerSwapIndex {V : Type*} (perm : Equiv.Perm V) : Equiv.Perm (Sum V V) where
  toFun
    | .inl value => .inr (perm value)
    | .inr value => .inl (perm.symm value)
  invFun
    | .inl value => .inr (perm value)
    | .inr value => .inl (perm.symm value)
  left_inv := by
    intro label
    cases label with
    | inl value => simp
    | inr value => simp
  right_inv := by
    intro label
    cases label with
    | inl value => simp
    | inr value => simp

/-- Relabel a probability vector along a finite permutation. -/
def relabelWeights {V : Type*} [Fintype V] (perm : Equiv.Perm V) (weights : Weights V) :
    Weights V := by
  refine ⟨fun v => weights.1 (perm.symm v), fun v => weights.2.1 _, ?_⟩
  exact (perm.symm.sum_comp (fun v => weights.1 v)).trans weights.2.2

private def childSwapIndex {A : Type*} : Equiv.Perm (A × A) where
  toFun pair := (pair.2, pair.1)
  invFun pair := (pair.2, pair.1)
  left_inv := by rintro ⟨first, second⟩; rfl
  right_inv := by rintro ⟨first, second⟩; rfl

theorem productWeights_childSwap {A : Type*} [Fintype A]
    (left right : Weights A) :
    relabelWeights childSwapIndex (productWeights left right) = productWeights right left := by
  apply Subtype.ext
  funext pair
  rcases pair with ⟨first, second⟩
  simp [relabelWeights, childSwapIndex, productWeights, mul_comm]

/-- Interpolate two stock-layer distributions, with the layer mass equal to `t`.
This is the normalized form of the product-over-layer-mass formula: the child
weights in each layer are probability vectors, so the factors `1-t` and `t`
already carry the required layer totals. -/
def layerWeights {V : Type*} [Fintype V] (t : unitInterval)
    (old new : Weights V) : Weights (Sum V V) := by
  refine ⟨Sum.elim (fun v => (1 - (t : ℝ)) * old.1 v)
      (fun v => (t : ℝ) * new.1 v), ?_, ?_⟩
  · intro label
    cases label with
    | inl v => exact mul_nonneg (sub_nonneg.mpr t.2.2) (old.2.1 v)
    | inr v => exact mul_nonneg t.2.1 (new.2.1 v)
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    calc
      _ = (1 - (t : ℝ)) * (∑ v, old.1 v) + (t : ℝ) * (∑ v, new.1 v) := by
        rw [Finset.mul_sum, Finset.mul_sum]
      _ = 1 := by rw [old.2.2, new.2.2]; ring

theorem layerWeights_masses {V : Type*} [Fintype V] (t : unitInterval)
    (old new : Weights V) :
    (∑ v, (layerWeights t old new).1 (.inl v) = 1 - (t : ℝ)) ∧
      (∑ v, (layerWeights t old new).1 (.inr v) = (t : ℝ)) := by
  simp only [layerWeights, Sum.elim_inl, Sum.elim_inr]
  constructor
  · calc
      ∑ v, (1 - (t : ℝ)) * old.1 v =
          (1 - (t : ℝ)) * ∑ v, old.1 v := by rw [Finset.mul_sum]
      _ = 1 - (t : ℝ) := by rw [old.2.2]; ring
  · calc
      ∑ v, (t : ℝ) * new.1 v = (t : ℝ) * ∑ v, new.1 v := by rw [Finset.mul_sum]
      _ = (t : ℝ) := by rw [new.2.2]; ring

private def unitZero : unitInterval := ⟨0, by norm_num⟩
private def unitOne : unitInterval := ⟨1, by norm_num⟩

theorem layerWeights_parent_boundary {V : Type*} [Fintype V]
    (old new : Weights V) (perm : Equiv.Perm V)
    (hnew : new = relabelWeights perm old) :
    layerWeights unitOne old new =
      relabelWeights (layerSwapIndex perm) (layerWeights unitZero old new) := by
  apply Subtype.ext
  funext label
  cases label with
  | inl v => simp [layerWeights, relabelWeights, layerSwapIndex, unitOne, unitZero]
  | inr v => simp [layerWeights, relabelWeights, layerSwapIndex, unitOne, unitZero, hnew]

/-- The product-weight map on a parent-transport cylinder. Its domain is the
parent interval times the two child-loop parameter spaces. -/
def productCylinderMap {X A : Type*} [TopologicalSpace X] [Fintype A]
    (oldLeft oldRight newLeft newRight : C(X, Weights A)) :
    C(unitInterval × (X × X), Weights (Sum (A × A) (A × A))) where
  toFun point :=
    layerWeights point.1
      (productWeights (oldLeft point.2.1) (oldRight point.2.2))
      (productWeights (newLeft point.2.1) (newRight point.2.2))
  continuous_toFun := by
    have time : Continuous (fun point : unitInterval × (X × X) => (point.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have oldJoint : Continuous (fun point : unitInterval × (X × X) =>
        productWeights (oldLeft point.2.1) (oldRight point.2.2)) := by
      exact (productWeightsMap oldLeft oldRight).continuous.comp
        continuous_snd
    have newJoint : Continuous (fun point : unitInterval × (X × X) =>
        productWeights (newLeft point.2.1) (newRight point.2.2)) := by
      exact (productWeightsMap newLeft newRight).continuous.comp
        continuous_snd
    apply Continuous.subtype_mk
    apply continuous_pi
    intro label
    cases label with
    | inl pair =>
        exact (continuous_const.sub time).mul
          ((continuous_apply pair).comp (continuous_subtype_val.comp oldJoint))
    | inr pair =>
        exact time.mul
          ((continuous_apply pair).comp (continuous_subtype_val.comp newJoint))

/-- At the identified parent boundary, exchanging the child coordinates and
the two layers gives exactly the same barycentric vector. -/
theorem productCylinderMap_parent_boundary {X A : Type*} [TopologicalSpace X]
    [Fintype A] (oldLeft oldRight newLeft newRight : C(X, Weights A))
    (leftMatch rightMatch : X → Prop)
    (leftBoundary : ∀ x, leftMatch x → newLeft x = oldRight x)
    (rightBoundary : ∀ x, rightMatch x → newRight x = oldLeft x)
    (x y : X) (hx : leftMatch x) (hy : rightMatch y) :
    productCylinderMap oldLeft oldRight newLeft newRight (unitOne, (x, y)) =
      relabelWeights parentSwapIndex
        (productCylinderMap oldLeft oldRight newLeft newRight (unitZero, (y, x))) := by
  have hnew :
      productWeights (newLeft x) (newRight y) =
        relabelWeights childSwapIndex (productWeights (oldLeft y) (oldRight x)) := by
    rw [leftBoundary x hx, rightBoundary y hy]
    exact (productWeights_childSwap (oldLeft y) (oldRight x)).symm
  apply Subtype.ext
  funext label
  cases label with
  | inl pair =>
      rcases pair with ⟨first, second⟩
      simp [productCylinderMap, layerWeights, relabelWeights, parentSwapIndex,
        unitZero, unitOne]
  | inr pair =>
      rcases pair with ⟨first, second⟩
      have hvalue := congrArg (fun weights : Weights (A × A) => weights.1 (first, second)) hnew
      have hvalue' :
          (productWeights (newLeft x) (newRight y)).1 (first, second) =
            (productWeights (oldLeft y) (oldRight x)).1 (second, first) := by
        simpa [relabelWeights, childSwapIndex] using hvalue
      simpa [productCylinderMap, layerWeights, relabelWeights, parentSwapIndex,
        unitZero, unitOne] using hvalue'

end FairDivision.Topology.SimplexLayerProducts
