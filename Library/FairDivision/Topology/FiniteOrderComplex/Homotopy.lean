import FairDivision.Topology.FiniteOrderComplex.Realization
import FairDivision.Topology.FiniteSimplexSupportMap
import Mathlib.Order.Extension.Linear

/-! Realization and homotopy for maps of finite partially ordered sets. -/

set_option autoImplicit false

namespace FairDivision.Topology.FiniteOrderComplex

open FairDivision.Topology
open FairDivision.Topology.NerveConnectivity

/-- Push probability weights along an order-preserving vertex map. -/
noncomputable def realizeOrderMap {V W : Type*} [Fintype V] [Fintype W]
    [Preorder V] [Preorder W] (f : V →o W) : C(OrderPoint V, OrderPoint W) := by
  classical
  refine ⟨fun x => ⟨stdSimplex.map f x.val, ?_⟩, ?_⟩
  · change finiteSimplexSupport (stdSimplex.map f x.val) ∈ orderComplex W
    rw [mem_orderComplex_iff]
    refine ⟨finiteSimplexSupport_nonempty _, ?_⟩
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ :=
      Finset.mem_image.mp (FairDivision.Topology.finiteSimplexSupport_map_subset f x.val ha)
    obtain ⟨j, hj, rfl⟩ :=
      Finset.mem_image.mp (FairDivision.Topology.finiteSimplexSupport_map_subset f x.val hb)
    rcases x.property.2 i hi j hj with hij | hji
    · exact Or.inl (f.monotone hij)
    · exact Or.inr (f.monotone hji)
  · exact ((stdSimplex.continuous_map f).comp continuous_subtype_val).subtype_mk _

@[simp] theorem realizeOrderMap_val {V W : Type*} [Fintype V] [Fintype W]
    [Preorder V] [Preorder W] (f : V →o W) (x : OrderPoint V) :
    (realizeOrderMap f x).val = stdSimplex.map f x.val :=
  rfl

theorem realizeOrderMap_comp {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    [Preorder A] [Preorder B] [Preorder D] (f : A →o B) (g : B →o D) :
    (realizeOrderMap g).comp (realizeOrderMap f) = realizeOrderMap (g.comp f) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact stdSimplex.map_comp_apply f g x.val

theorem realizeOrderMap_id (A : Type*) [Fintype A] [Preorder A] :
    realizeOrderMap (OrderHom.id : A →o A) = ContinuousMap.id (OrderPoint A) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact stdSimplex.map_id_apply x.val

private theorem homotopic_of_support_union {X W : Type*} [TopologicalSpace X]
    [Fintype W] [DecidableEq W] [Preorder W] (f g : C(X, OrderPoint W))
    (hface : ∀ x, finiteSimplexSupport (f x).val ∪ finiteSimplexSupport (g x).val ∈
      orderComplex W) :
    f.Homotopic g := by
  let segment (z : unitInterval × X) : W → ℝ :=
    (1 - (z.1 : ℝ)) • (f z.2).val.val + (z.1 : ℝ) • (g z.2).val.val
  have inSimplex (z : unitInterval × X) : segment z ∈ stdSimplex ℝ W := by
    exact convex_stdSimplex ℝ W (f z.2).val.property (g z.2).val.property
      (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel 1 (z.1 : ℝ))
  let lot (z : unitInterval × X) : stdSimplex ℝ W := ⟨segment z, inSimplex z⟩
  have support_subset (z : unitInterval × X) :
      finiteSimplexSupport (lot z) ⊆
        finiteSimplexSupport (f z.2).val ∪ finiteSimplexSupport (g z.2).val := by
    intro w hw
    by_contra outside
    have hf : w ∉ finiteSimplexSupport (f z.2).val :=
      fun h => outside (Finset.mem_union_left _ h)
    have hg : w ∉ finiteSimplexSupport (g z.2).val :=
      fun h => outside (Finset.mem_union_right _ h)
    have hf_zero := coord_eq_zero_of_not_mem_support (f z.2).val hf
    have hg_zero := coord_eq_zero_of_not_mem_support (g z.2).val hg
    have positive := (mem_finiteSimplexSupport_iff (lot z) w).mp hw
    change 0 < (1 - (z.1 : ℝ)) * (f z.2).val.val w + (z.1 : ℝ) * (g z.2).val.val w at positive
    simp [hf_zero, hg_zero] at positive
  have isChain (z : unitInterval × X) : lot z ∈ simplicialRealization (orderComplex W) :=
    ((orderComplex W).isRelLowerSet_faces (hface z.2)).2 (support_subset z)
      (finiteSimplexSupport_nonempty _)
  have hsegment : Continuous segment := by
    dsimp [segment]
    fun_prop
  refine ⟨{
    toContinuousMap := ⟨fun z => ⟨lot z, isChain z⟩, (hsegment.subtype_mk _).subtype_mk _⟩
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    simp [lot, segment]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    simp [lot, segment]

/-- Switch vertices from f to g in decreasing linear-extension order.
Successive images of any chain belong to a common chain. -/
theorem orderMap_homotopic_of_le {V W : Type*} [Fintype V] [Fintype W]
    [PartialOrder V] [Preorder W] (f g : V →o W) (hle : ∀ x, f x ≤ g x) :
    (realizeOrderMap f).Homotopic (realizeOrderMap g) := by
  classical
  letI : Fintype (LinearExtension V) := inferInstanceAs (Fintype V)
  let order := Fintype.orderIsoFinOfCardEq (LinearExtension V) (k := Fintype.card V) rfl
  let rank (x : V) : ℕ := (order.symm (toLinearExtension x)).val
  have rank_mono : Monotone rank :=
    fun _ _ h => Fin.le_iff_val_le_val.mp (order.symm.monotone (toLinearExtension.monotone h))
  have rank_injective : Function.Injective rank := by
    intro x y h
    have hfin : order.symm (toLinearExtension x) = order.symm (toLinearExtension y) :=
      Fin.ext h
    exact order.symm.injective hfin
  let step (k : ℕ) : V →o W :=
    ⟨fun x => if k ≤ rank x then g x else f x, by
      intro a b hab
      by_cases ha : k ≤ rank a
      · have hb := ha.trans (rank_mono hab)
        simpa [ha, hb] using g.monotone hab
      · by_cases hb : k ≤ rank b
        · simpa [ha, hb] using (f.monotone hab).trans (hle b)
        · simpa [ha, hb] using f.monotone hab⟩
  have cross (k i j : ℕ) (hi : i = k ∨ i = k + 1) (hj : j = k ∨ j = k + 1)
      {a b : V} (hab : a ≤ b) (different : a ≠ b) : step i a ≤ step j b := by
    have ranks : rank a < rank b := lt_of_le_of_ne (rank_mono hab) (rank_injective.ne different)
    change (if i ≤ rank a then g a else f a) ≤ (if j ≤ rank b then g b else f b)
    by_cases ha : i ≤ rank a
    · have hb : j ≤ rank b := by omega
      simpa [ha, hb] using g.monotone hab
    · by_cases hb : j ≤ rank b
      · simpa [ha, hb] using (f.monotone hab).trans (hle b)
      · simpa [ha, hb] using f.monotone hab
  have adjacent (k : ℕ) :
      (realizeOrderMap (step k)).Homotopic (realizeOrderMap (step (k + 1))) := by
    apply homotopic_of_support_union
    intro x
    rw [mem_orderComplex_iff]
    refine ⟨(finiteSimplexSupport_nonempty _).mono Finset.subset_union_left, ?_⟩
    have preimage (w : W) (hw : w ∈ finiteSimplexSupport (realizeOrderMap (step k) x).val ∪
        finiteSimplexSupport (realizeOrderMap (step (k + 1)) x).val) :
        ∃ i, (i = k ∨ i = k + 1) ∧ ∃ a ∈ finiteSimplexSupport x.val, step i a = w := by
      rcases Finset.mem_union.mp hw with h | h
      · rw [realizeOrderMap_val] at h
        exact ⟨k, Or.inl rfl, Finset.mem_image.mp
          (FairDivision.Topology.finiteSimplexSupport_map_subset (step k) x.val h)⟩
      · rw [realizeOrderMap_val] at h
        exact ⟨k + 1, Or.inr rfl, Finset.mem_image.mp
          (FairDivision.Topology.finiteSimplexSupport_map_subset (step (k + 1)) x.val h)⟩
    intro w hw z hz
    obtain ⟨i, hi, a, ha, rfl⟩ := preimage w hw
    obtain ⟨j, hj, b, hb, rfl⟩ := preimage z hz
    by_cases equal : a = b
    · subst b
      change (if i ≤ rank a then g a else f a) ≤ (if j ≤ rank a then g a else f a) ∨
        (if j ≤ rank a then g a else f a) ≤ (if i ≤ rank a then g a else f a)
      split_ifs <;> first | exact Or.inl le_rfl | exact Or.inl (hle a) | exact Or.inr (hle a)
    · rcases x.property.2 a ha b hb with hab | hba
      · exact Or.inl (cross k i j hi hj hab equal)
      · exact Or.inr (cross k j i hj hi hba (Ne.symm equal))
  have stages (k : ℕ) :
      (realizeOrderMap (step 0)).Homotopic (realizeOrderMap (step k)) := by
    induction k with
    | zero => exact ContinuousMap.Homotopic.refl _
    | succ k ih => exact ih.trans (adjacent k)
  have hstart : step 0 = g := by
    ext x
    simp [step]
  have hfinish : step (Fintype.card V) = f := by
    ext x
    have below : rank x < Fintype.card V := (order.symm (toLinearExtension x)).isLt
    change (if Fintype.card V ≤ rank x then g x else f x) = f x
    exact if_neg (not_le.mpr below)
  simpa only [hstart, hfinish] using (stages (Fintype.card V)).symm

end FairDivision.Topology.FiniteOrderComplex
