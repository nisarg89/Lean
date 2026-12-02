import BalancedFairDivision.Addendum.FourAgentTorusAssembly
import FairDivision.Topology.FiniteSimplexSupportMap

/-! Push finite probability weights along complete-allocation maps. -/

set_option autoImplicit false
set_option linter.deprecated false

open scoped BigOperators

namespace FairDivision.BF.Addendum.FourAgentTorusFamilyModel

open FairDivision FourAgentTorusAssembly FairDivision.Topology

/-- The standard simplex map in the weight notation used for the torus. -/
noncomputable def pushWeights {V W : Type*} [Fintype V] [Fintype W] (f : V → W) :
    Weights V → Weights W := stdSimplex.map f

theorem continuous_pushWeights {V W : Type*} [Fintype V] [Fintype W] (f : V → W) :
    Continuous (pushWeights f) := stdSimplex.continuous_map f

open Classical in
theorem pushWeights_apply {V W : Type*} [Fintype V] [Fintype W] (f : V → W)
    (w : Weights V) (b : W) :
    (pushWeights f w).1 b = ∑ a : V, if f a = b then w.1 a else 0 := by
  change FunOnFinite.linearMap ℝ ℝ f w.1 b = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

theorem exists_of_pushWeights_pos {V W : Type*} [Fintype V] [Fintype W]
    (f : V → W) (w : Weights V) (b : W) (hb : 0 < (pushWeights f w).1 b) :
    ∃ a, f a = b ∧ 0 < w.1 a := by
  classical
  have hmem := (mem_finiteSimplexSupport_iff (stdSimplex.map f w) b).2 hb
  obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp (finiteSimplexSupport_map_subset f w hmem)
  exact ⟨a, hab, (mem_finiteSimplexSupport_iff w a).1 ha⟩

/-- A map of positive support vertices suffices for pushforward equivariance. -/
theorem pushWeights_relabel {V W : Type*} [Fintype V] [Fintype W] (f g : V → W)
    (e : Equiv.Perm V) (p : Equiv.Perm W) (w : Weights V)
    (h : ∀ a, 0 < w.1 a → g (e a) = p (f a)) :
    pushWeights g (relabelWeights e w) = relabelWeights p (pushWeights f w) := by
  classical
  apply Subtype.ext
  funext b
  change (pushWeights g (relabelWeights e w)).1 b = (pushWeights f w).1 (p.symm b)
  rw [pushWeights_apply, pushWeights_apply]
  calc
    _ = ∑ a : V, if g (e a) = b then (relabelWeights e w).1 (e a) else 0 :=
      (Equiv.sum_comp e (fun a => if g a = b then (relabelWeights e w).1 a else 0)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      have ha : (relabelWeights e w).1 (e a) = w.1 a := by
        change w.1 (e.symm (e a)) = w.1 a
        rw [Equiv.symm_apply_apply]
      rw [ha]
      by_cases hpa : 0 < w.1 a
      · rw [h a hpa]
        simp only [p.eq_symm_apply]
      · have hz := le_antisymm (le_of_not_gt hpa) (w.2.1 a)
        simp [hz]

/-- Push a supported clique of weighted vertices into the allocation flag. -/
noncomputable def pushFlag {V : Type*} [Fintype V] {m : ℕ}
    (f : V → Allocation 4 m) (w : Weights V)
    (good : ∀ a, 0 < w.1 a → GoodFourAllocation (f a))
    (close : ∀ a b, 0 < w.1 a → 0 < w.1 b → OneCloseAllocation (f a) (f b)) :
    AllocationFlagRealization m := by
  refine ⟨pushWeights f w, ?_, ?_⟩
  · intro A hA
    obtain ⟨a, rfl, ha⟩ := exists_of_pushWeights_pos f w A hA
    exact good a ha
  · intro A B hA hB
    obtain ⟨a, rfl, ha⟩ := exists_of_pushWeights_pos f w A hA
    obtain ⟨b, rfl, hb⟩ := exists_of_pushWeights_pos f w B hB
    exact close a b ha hb

theorem productWeights_pos {V : Type*} [Fintype V] (L R : Weights V) {a b : V}
    (h : 0 < (productWeights L R).1 (a, b)) : 0 < L.1 a ∧ 0 < R.1 b := by
  have h' : 0 < L.1 a * R.1 b := h
  constructor
  · by_contra! hL
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hL (R.2.1 b))) h'
  · by_contra! hR
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (L.2.1 a) hR)) h'

theorem productWeights_relabel {V : Type*} [Fintype V] (L R : Weights V)
    (a b : Equiv.Perm V) :
    productWeights (relabelWeights a L) (relabelWeights b R) =
      relabelWeights (a.prodCongr b) (productWeights L R) := by
  apply Subtype.ext
  rfl

@[simp] theorem relabelWeights_one {V : Type*} [Fintype V] (w : Weights V) :
    relabelWeights (Equiv.refl V) w = w := by
  apply Subtype.ext
  rfl

theorem layerWeights_relabel {V : Type*} [Fintype V] (L R : Weights V)
    (a b : Equiv.Perm V) (t : unitInterval) :
    layerWeights t (relabelWeights a L) (relabelWeights b R) =
      relabelWeights (a.sumCongr b) (layerWeights t L R) := by
  apply Subtype.ext
  funext side
  cases side <;> rfl

end FairDivision.BF.Addendum.FourAgentTorusFamilyModel
