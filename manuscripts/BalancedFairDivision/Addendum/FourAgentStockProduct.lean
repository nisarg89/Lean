import BalancedFairDivision.Addendum.FourAgentWeightTransport
import BalancedFairDivision.Addendum.FourAgentCombinedAllocation

/-! Synchronized products of balanced binary stock families. -/

set_option autoImplicit false

open scoped Topology BigOperators

namespace FairDivision.BF.Addendum.FourAgentTorusFamilyModel

open FairDivision FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.WeightModel
open FairDivision.Finite.CyclicStockTransport
open FourAgentTorusAssembly FourAgentObstructionModel

private abbrev PairIndex (m : ℕ) := Binary m × Binary m

private def pairVertex {m : ℕ} (p : PairIndex m) : Allocation 4 m := combinedAllocation p.1 p.2

private def layerVertex {m : ℕ} : Sum (PairIndex m) (PairIndex m) → Allocation 4 m :=
  Sum.elim pairVertex pairVertex

private def stockWeightsMap {X : Type*} [TopologicalSpace X] {m : ℕ} {S : Finset (Fin m)}
    (f : C(X, StockPoint S)) : C(X, Weights (Binary m)) :=
  ⟨fun x => (f x).1, continuous_subtype_val.comp f.continuous⟩

private theorem push_pair_eq {m : ℕ} (L R : Weights (Binary m)) (A : Allocation 4 m) :
    (pushWeights pairVertex (productWeights L R)).1 A = combinedWeight L R A := by
  classical
  rw [pushWeights_apply, Fintype.sum_prod_type]
  unfold combinedWeight
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : combinedAllocation p q = A <;> simp [pairVertex, productWeights, h]

private theorem push_layer_start {m : ℕ} (L R : Weights (PairIndex m)) (A : Allocation 4 m) :
    (pushWeights layerVertex (layerWeights startTime L R)).1 A = (pushWeights pairVertex L).1 A := by
  classical
  rw [pushWeights_apply, Fintype.sum_sum_type, pushWeights_apply]
  simp [layerVertex, layerWeights, startTime]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : pairVertex p = A <;> simp [h]

private theorem push_layer_end {m : ℕ} (L R : Weights (PairIndex m)) (A : Allocation 4 m) :
    (pushWeights layerVertex (layerWeights endTime L R)).1 A = (pushWeights pairVertex R).1 A := by
  classical
  rw [pushWeights_apply, Fintype.sum_sum_type, pushWeights_apply]
  simp [layerVertex, layerWeights, endTime]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : pairVertex p = A <;> simp [h]

private def leftPairPerm (m : ℕ) : Equiv.Perm (PairIndex m) :=
  (binaryPerm m).prodCongr (Equiv.refl _)

private def rightPairPerm (m : ℕ) : Equiv.Perm (PairIndex m) :=
  (Equiv.refl _).prodCongr (binaryPerm m)

private theorem pair_good {m : ℕ} {S T : Finset (Fin m)} (h : BalancedParents S T)
    (L : StockPoint S) (R : StockPoint T) (p : PairIndex m)
    (hp : 0 < (productWeights L.1 R.1).1 p) : GoodFourAllocation (pairVertex p) := by
  rcases p with ⟨a, b⟩
  obtain ⟨ha, hb⟩ := productWeights_pos L.1 R.1 hp
  exact (combinedAllocation_spec h (L.2.1 a ha) (R.2.1 b hb)).1

private theorem pair_close {m : ℕ} {S T S' T' : Finset (Fin m)}
    (h : BalancedParents S T) (h' : BalancedParents S' T')
    (L : StockPoint S) (R : StockPoint T) (L' : StockPoint S') (R' : StockPoint T')
    (hl : ∀ a b, 0 < L.1.1 a → 0 < L'.1.1 b → OneClose a b)
    (hr : ∀ a b, 0 < R.1.1 a → 0 < R'.1.1 b → OneClose a b)
    (p q : PairIndex m) (hp : 0 < (productWeights L.1 R.1).1 p)
    (hq : 0 < (productWeights L'.1 R'.1).1 q) :
    OneCloseAllocation (pairVertex p) (pairVertex q) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  obtain ⟨ha, hb⟩ := productWeights_pos L.1 R.1 hp
  obtain ⟨ha', hb'⟩ := productWeights_pos L'.1 R'.1 hq
  exact combinedAllocation_oneClose h h' (L.2.1 a ha) (R.2.1 b hb)
    (L'.2.1 a' ha') (R'.2.1 b' hb') (hl a a' ha ha') (hr b b' hb hb')

private theorem pair_left {m : ℕ} {S T : Finset (Fin m)} (h : BalancedParents S T)
    (L : StockPoint S) (R : StockPoint T) (p : PairIndex m)
    (hp : 0 < (productWeights L.1 R.1).1 p) :
    pairVertex (leftPairPerm m p) = relabelAllocation leftPermutation (pairVertex p) := by
  rcases p with ⟨a, b⟩
  obtain ⟨ha, hb⟩ := productWeights_pos L.1 R.1 hp
  exact combinedAllocation_left h (L.2.1 a ha) (R.2.1 b hb)

private theorem pair_right {m : ℕ} {S T : Finset (Fin m)} (h : BalancedParents S T)
    (L : StockPoint S) (R : StockPoint T) (p : PairIndex m)
    (hp : 0 < (productWeights L.1 R.1).1 p) :
    pairVertex (rightPairPerm m p) = relabelAllocation rightPermutation (pairVertex p) := by
  rcases p with ⟨a, b⟩
  obtain ⟨ha, hb⟩ := productWeights_pos L.1 R.1 hp
  exact combinedAllocation_right h (L.2.1 a ha) (R.2.1 b hb)

private theorem productWeights_left {m : ℕ} (L R : Weights (Binary m)) :
    productWeights (relabelWeights (binaryPerm m) L) R =
      relabelWeights (leftPairPerm m) (productWeights L R) := by
  simpa only [leftPairPerm, relabelWeights_one] using
    productWeights_relabel L R (binaryPerm m) (Equiv.refl _)

private theorem productWeights_right {m : ℕ} (L R : Weights (Binary m)) :
    productWeights L (relabelWeights (binaryPerm m) R) =
      relabelWeights (rightPairPerm m) (productWeights L R) := by
  simpa only [rightPairPerm, relabelWeights_one] using
    productWeights_relabel L R (Equiv.refl _) (binaryPerm m)

theorem combinedWeight_exchanged {m : ℕ} {S T : Finset (Fin m)} (h : BalancedParents S T)
    (L : StockPoint S) (R : StockPoint T) (A : Allocation 4 m) :
    combinedWeight R.1 L.1 A =
      combinedWeight L.1 R.1 ((relabelAllocation parentPermutation).symm A) := by
  let exchange : Equiv.Perm (PairIndex m) := Equiv.prodComm _ _
  have hswap : productWeights R.1 L.1 = relabelWeights exchange (productWeights L.1 R.1) := by
    apply Subtype.ext
    funext p
    exact mul_comm _ _
  rw [← push_pair_eq L.1 R.1, ← push_pair_eq R.1 L.1, hswap]
  change (pushWeights pairVertex (relabelWeights exchange (productWeights L.1 R.1))).1 A =
    (relabelWeights (relabelAllocation parentPermutation) (pushWeights pairVertex
      (productWeights L.1 R.1))).1 A
  apply congrArg (fun w : Weights (Allocation 4 m) => w.1 A)
  apply pushWeights_relabel
  rintro ⟨a, b⟩ hp
  obtain ⟨ha, hb⟩ := productWeights_pos L.1 R.1 hp
  exact combinedAllocation_parent h (L.2.1 a ha) (R.2.1 b hb)

theorem fixed_stock_product {m : ℕ} {S T : Finset (Fin m)} (h : BalancedParents S T)
    (L : C(FairDivision.Finite.ProjectionRanking.Model.Circle × unitInterval, StockPoint S))
    (R : C(FairDivision.Finite.ProjectionRanking.Model.Circle × unitInterval, StockPoint T))
    (hL : ∀ u t, (L (halfTurn u, t)).1 = relabelWeights (binaryPerm m) (L (u, t)).1)
    (hR : ∀ v t, (R (halfTurn v, t)).1 = relabelWeights (binaryPerm m) (R (v, t)).1) :
    ∃ H : C(ParentCylinder, AllocationFlagRealization m), ChildEquivariant H ∧
      ∀ u v t A, (H (u, v, t)).1.1 A = combinedWeight (L (u, t)).1 (R (v, t)).1 A := by
  let left := fun x : ParentCylinder => L (x.1, x.2.2)
  let right := fun x : ParentCylinder => R (x.2.1, x.2.2)
  let raw := fun x : ParentCylinder => productWeights (left x).1 (right x).1
  have hu : Continuous (fun x : ParentCylinder => x.1) := continuous_fst
  have hv : Continuous (fun x : ParentCylinder => x.2.1) := continuous_fst.comp continuous_snd
  have ht : Continuous (fun x : ParentCylinder => x.2.2) := continuous_snd.comp continuous_snd
  have hraw : Continuous raw :=
    (productWeightsMap (stockWeightsMap L) (stockWeightsMap R)).continuous.comp
      ((hu.prodMk ht).prodMk (hv.prodMk ht))
  let H : C(ParentCylinder, AllocationFlagRealization m) :=
    ⟨fun x => pushFlag pairVertex (raw x) (pair_good h (left x) (right x))
        (pair_close h h (left x) (right x) (left x) (right x) (left x).2.2 (right x).2.2),
      ((continuous_pushWeights pairVertex).comp hraw).subtype_mk _⟩
  refine ⟨H, ⟨?_, ?_⟩, ?_⟩
  · intro u v t
    change pushWeights pairVertex (productWeights (L (halfTurn u, t)).1 (R (v, t)).1) =
      relabelWeights _ (pushWeights pairVertex (productWeights (L (u, t)).1 (R (v, t)).1))
    rw [hL, productWeights_left]
    exact pushWeights_relabel pairVertex pairVertex _ _ _ (pair_left h (L (u, t)) (R (v, t)))
  · intro u v t
    change pushWeights pairVertex (productWeights (L (u, t)).1 (R (halfTurn v, t)).1) =
      relabelWeights _ (pushWeights pairVertex (productWeights (L (u, t)).1 (R (v, t)).1))
    rw [hR, productWeights_right]
    exact pushWeights_relabel pairVertex pairVertex _ _ _ (pair_right h (L (u, t)) (R (v, t)))
  · intro u v t A
    exact push_pair_eq (L (u, t)).1 (R (v, t)).1 A

private theorem first_layer_positive {V : Type*} [Fintype V] (t : unitInterval)
    (left right : Weights V) (p : V) (h : 0 < (layerWeights t left right).1 (.inl p)) :
    0 < left.1 p := by
  change 0 < (1 - t.val) * left.1 p at h
  by_contra! hp
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.2.2) hp)) h

private theorem second_layer_positive {V : Type*} [Fintype V] (t : unitInterval)
    (left right : Weights V) (p : V) (h : 0 < (layerWeights t left right).1 (.inr p)) :
    0 < right.1 p := by
  change 0 < t.val * right.1 p at h
  by_contra! hp
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos t.2.1 hp)) h

theorem synchronize_rank_loops {m : ℕ} {S₀ S₁ T₀ T₁ : Finset (Fin m)}
    (hS : BalancedParents S₀ S₁) (hT : BalancedParents T₀ T₁)
    (L₀ : StockLoop S₀) (L₁ : StockLoop S₁) (R₀ : StockLoop T₀) (R₁ : StockLoop T₁)
    (h₀ : ∀ u P Q, 0 < (L₀.map u).val.val P → 0 < (R₀.map u).val.val Q → OneClose P Q)
    (h₁ : ∀ u P Q, 0 < (L₁.map u).val.val P → 0 < (R₁.map u).val.val Q → OneClose P Q) :
    ∃ H : C(ParentCylinder, AllocationFlagRealization m), ChildEquivariant H ∧
      (∀ u v A, (H (u, v, startTime)).val.val A = combinedWeight (L₀.map u).val (L₁.map v).val A) ∧
      (∀ u v A, (H (u, v, endTime)).val.val A = combinedWeight (R₀.map u).val (R₁.map v).val A) := by
  let old := fun x : ParentCylinder => productWeights (L₀.map x.1).1 (L₁.map x.2.1).1
  let new := fun x : ParentCylinder => productWeights (R₀.map x.1).1 (R₁.map x.2.1).1
  let raw := fun x : ParentCylinder => layerWeights x.2.2 (old x) (new x)
  have hu : Continuous (fun x : ParentCylinder => x.1) := continuous_fst
  have hv : Continuous (fun x : ParentCylinder => x.2.1) := continuous_fst.comp continuous_snd
  have ht : Continuous (fun x : ParentCylinder => x.2.2) := continuous_snd.comp continuous_snd
  have hraw : Continuous raw :=
    (productCylinderMap (stockWeightsMap L₀.map) (stockWeightsMap L₁.map)
      (stockWeightsMap R₀.map) (stockWeightsMap R₁.map)).continuous.comp (ht.prodMk (hu.prodMk hv))
  have hgood (x : ParentCylinder) : ∀ p, 0 < (raw x).1 p → GoodFourAllocation (layerVertex p) := by
    intro p hp
    cases p with
    | inl p =>
      exact pair_good hS (L₀.map x.1) (L₁.map x.2.1) p
        (first_layer_positive x.2.2 (old x) (new x) p hp)
    | inr p =>
      exact pair_good hT (R₀.map x.1) (R₁.map x.2.1) p
        (second_layer_positive x.2.2 (old x) (new x) p hp)
  have hclose (x : ParentCylinder) : ∀ a b, 0 < (raw x).1 a → 0 < (raw x).1 b →
      OneCloseAllocation (layerVertex a) (layerVertex b) :=
    layer_support_oneClose layerVertex x.2.2 (old x) (new x)
      (pair_close hS hS (L₀.map x.1) (L₁.map x.2.1) (L₀.map x.1) (L₁.map x.2.1)
        (L₀.map x.1).2.2 (L₁.map x.2.1).2.2)
      (pair_close hT hT (R₀.map x.1) (R₁.map x.2.1) (R₀.map x.1) (R₁.map x.2.1)
        (R₀.map x.1).2.2 (R₁.map x.2.1).2.2)
      (pair_close hS hT (L₀.map x.1) (L₁.map x.2.1) (R₀.map x.1) (R₁.map x.2.1)
        (h₀ x.1) (h₁ x.2.1))
  let H : C(ParentCylinder, AllocationFlagRealization m) :=
    ⟨fun x => pushFlag layerVertex (raw x) (hgood x) (hclose x),
      ((continuous_pushWeights layerVertex).comp hraw).subtype_mk _⟩
  refine ⟨H, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro u v t
    have heq : raw (halfTurn u, v, t) = relabelWeights
        ((leftPairPerm m).sumCongr (leftPairPerm m)) (raw (u, v, t)) := by
      change layerWeights t (productWeights (L₀.map (halfTurn u)).1 (L₁.map v).1)
          (productWeights (R₀.map (halfTurn u)).1 (R₁.map v).1) = _
      rw [L₀.swap, R₀.swap, productWeights_left, productWeights_left]
      exact layerWeights_relabel (old (u, v, t)) (new (u, v, t)) _ _ t
    change pushWeights layerVertex (raw (halfTurn u, v, t)) =
      relabelWeights _ (pushWeights layerVertex (raw (u, v, t)))
    rw [heq]
    apply pushWeights_relabel
    intro p hp
    cases p with
    | inl p =>
      exact pair_left hS (L₀.map u) (L₁.map v) p
        (first_layer_positive t (old (u, v, t)) (new (u, v, t)) p hp)
    | inr p =>
      exact pair_left hT (R₀.map u) (R₁.map v) p
        (second_layer_positive t (old (u, v, t)) (new (u, v, t)) p hp)
  · intro u v t
    have heq : raw (u, halfTurn v, t) = relabelWeights
        ((rightPairPerm m).sumCongr (rightPairPerm m)) (raw (u, v, t)) := by
      change layerWeights t (productWeights (L₀.map u).1 (L₁.map (halfTurn v)).1)
          (productWeights (R₀.map u).1 (R₁.map (halfTurn v)).1) = _
      rw [L₁.swap, R₁.swap, productWeights_right, productWeights_right]
      exact layerWeights_relabel (old (u, v, t)) (new (u, v, t)) _ _ t
    change pushWeights layerVertex (raw (u, halfTurn v, t)) =
      relabelWeights _ (pushWeights layerVertex (raw (u, v, t)))
    rw [heq]
    apply pushWeights_relabel
    intro p hp
    cases p with
    | inl p =>
      exact pair_right hS (L₀.map u) (L₁.map v) p
        (first_layer_positive t (old (u, v, t)) (new (u, v, t)) p hp)
    | inr p =>
      exact pair_right hT (R₀.map u) (R₁.map v) p
        (second_layer_positive t (old (u, v, t)) (new (u, v, t)) p hp)
  · intro u v A
    change (pushWeights layerVertex (layerWeights startTime (old (u, v, startTime))
      (new (u, v, startTime)))).1 A = _
    rw [push_layer_start]
    exact push_pair_eq (L₀.map u).1 (L₁.map v).1 A
  · intro u v A
    change (pushWeights layerVertex (layerWeights endTime (old (u, v, endTime))
      (new (u, v, endTime)))).1 A = _
    rw [push_layer_end]
    exact push_pair_eq (R₀.map u).1 (R₁.map v).1 A

end FairDivision.BF.Addendum.FourAgentTorusFamilyModel
