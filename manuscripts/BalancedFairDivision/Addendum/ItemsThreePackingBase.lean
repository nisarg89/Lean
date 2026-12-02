import BalancedFairDivision.Addendum.ItemsThreeBoundedIntervals
import BalancedFairDivision.Addendum.ItemsThreeOrderHomotopy
import BalancedFairDivision.Addendum.ItemsThreePackingSpec
import BalancedFairDivision.Addendum.PoolSlotPacking
import FairDivision.Topology.NerveConnectivity.NullHomotopy
import FairDivision.Topology.NerveConnectivity.RealizationEquiv

/-! Contractibility when the ordered columns have separate minimum sizes. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreePackingBase

open ItemsThreePackingSpec ItemsThreeBoundedIntervals ItemsThreePoolRealization
open ItemsThreeOrderHomotopy PoolSlotPacking
open FairDivision.Topology
open FairDivision.Topology.NerveConnectivity
open scoped BigOperators

abbrev FixedPacking (m : ℕ) {columns : ℕ} (minimum : Fin columns → ℕ) :=
  {columnList : OrderedColumns m columns // ∀ c, minimum c ≤ (columnList.val c).card}

noncomputable instance {m columns : ℕ} {minimum : Fin columns → ℕ} :
    Fintype (FixedPacking m minimum) :=
  Fintype.ofFinite _

theorem boundedIntervalRepresentation {m : ℕ} (B : Finset (Fin m))
    (shape : HasAtMostIntervals 1 B) :
    ∃ a b, a ≤ b ∧ b ≤ m ∧ itemInterval m a b = B := by
  obtain ⟨pieces, count, repr⟩ := shape
  by_cases zero : pieces.card = 0
  · refine ⟨0, 0, le_rfl, Nat.zero_le _, ?_⟩
    rw [repr, Finset.card_eq_zero.mp zero]
    simp [itemInterval]
  · obtain ⟨ab, rfl⟩ := Finset.card_eq_one.mp (show pieces.card = 1 by omega)
    refine ⟨min ab.1 m, min (max ab.1 ab.2) m, by omega, min_le_right _ _, ?_⟩
    rw [repr, Finset.singleton_biUnion]
    ext item
    simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and]
    have bound := item.isLt
    omega

theorem card_boundedInterval {m a b : ℕ} (_ordered : a ≤ b) (bounded : b ≤ m) :
    (itemInterval m a b).card = b - a := by
  rw [← Finset.card_map (f := Fin.valEmbedding), map_itemInterval, min_eq_left bounded, Nat.card_Ico]

private theorem endpoints_mono {m a b c d : ℕ} (ab : a ≤ b) (bm : b ≤ m)
    (included : itemInterval m a b ⊆ itemInterval m c d) :
    a = b ∨ c ≤ a ∧ b ≤ d := by
  by_cases same : a = b
  · exact Or.inl same
  · let first : Fin m := ⟨a, by omega⟩
    let last : Fin m := ⟨b - 1, by omega⟩
    have first_mem : first ∈ itemInterval m a b := by
      simp [itemInterval, first, show a < b by omega]
    have last_mem : last ∈ itemInterval m a b := by
      simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, last]
      omega
    have hf := included first_mem
    have hl := included last_mem
    simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, first, last] at hf hl
    exact Or.inr ⟨hf.1, by omega⟩

private abbrev ColumnEndpoints {m : ℕ} (bundle : Finset (Fin m)) :=
  {ends : ℕ × ℕ // ends.1 ≤ ends.2 ∧ ends.2 ≤ m ∧ itemInterval m ends.1 ends.2 = bundle}

private noncomputable def chooseEndpoints {m : ℕ} (bundle : Finset (Fin m))
    (shape : HasAtMostIntervals 1 bundle) : ColumnEndpoints bundle :=
  Classical.choice (by
    obtain ⟨a, b, hab, hbm, repr⟩ := boundedIntervalRepresentation bundle shape
    exact ⟨⟨(a,b), hab, hbm, repr⟩⟩)

private noncomputable def rawPacking {m columns : ℕ} {minimum : Fin columns → ℕ}
    (packing : FixedPacking m minimum) : Configuration m minimum := by
  let ends (c : Fin columns) := chooseEndpoints (packing.val.val c) (packing.val.property.1 c)
  refine ⟨fun c => (ends c).val.1, fun c => (ends c).val.2, ?_,
    fun c => (ends c).property.2.1, ?_⟩
  · intro c
    have ordered := (ends c).property.1
    have size := card_boundedInterval (ends c).property.1 (ends c).property.2.1
    rw [(ends c).property.2.2] at size
    have minimum_met := packing.property c
    omega
  · intro before after earlier before_nonempty after_nonempty
    let b := ends before
    let a := ends after
    have hbound_before := b.property.2.1
    have hbound_after := a.property.2.1
    let first : Fin m := ⟨b.val.2 - 1, by change b.val.1 < b.val.2 at before_nonempty; omega⟩
    let last : Fin m := ⟨a.val.1, by change a.val.1 < a.val.2 at after_nonempty; omega⟩
    have first_mem : first ∈ packing.val.val before := by
      rw [← b.property.2.2]
      simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, first]
      change b.val.1 < b.val.2 at before_nonempty
      omega
    have last_mem : last ∈ packing.val.val after := by
      rw [← a.property.2.2]
      simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, last]
      exact ⟨le_rfl, after_nonempty⟩
    have ordered := packing.val.property.2 before after earlier first first_mem last last_mem
    change b.val.2 - 1 < a.val.1 at ordered
    change b.val.2 ≤ a.val.1
    omega

noncomputable def encodePacking {m columns : ℕ} {minimum : Fin columns → ℕ} :
    FixedPacking m minimum →o Configuration m minimum where
  toFun := rawPacking
  monotone' := by
    intro first second ordered c
    let a := chooseEndpoints (first.val.val c) (first.val.property.1 c)
    let b := chooseEndpoints (second.val.val c) (second.val.property.1 c)
    have subset : first.val.val c ⊆ second.val.val c := ordered c
    rw [← a.property.2.2, ← b.property.2.2] at subset
    exact endpoints_mono a.property.1 a.property.2.1 subset

def decodePacking {m columns : ℕ} {minimum : Fin columns → ℕ} :
    Configuration m minimum →o FixedPacking m minimum where
  toFun config := by
    refine ⟨⟨fun c => itemInterval m (config.left c) (config.right c), ?_, ?_⟩, ?_⟩
    · intro c
      exact ⟨{(config.left c, config.right c)}, by simp, by simp⟩
    · intro c d order x hx y hy
      simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have nonempty_c : config.left c < config.right c := by omega
      have nonempty_d : config.left d < config.right d := by omega
      have includes := config.ordered order nonempty_c nonempty_d
      exact Fin.lt_def.mpr (by omega)
    · intro c
      have minimum_met := config.length_le c
      rw [card_boundedInterval (by omega : config.left c ≤ config.right c) (config.right_le c)]
      omega
  monotone' := by
    intro first second ordered c item mem
    change item ∈ itemInterval m (second.left c) (second.right c)
    change item ∈ itemInterval m (first.left c) (first.right c) at mem
    simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and] at mem ⊢
    rcases ordered c with empty | includes
    · omega
    · exact ⟨includes.1.trans mem.1, mem.2.trans_le includes.2⟩

theorem decode_encodePacking {m columns : ℕ} {minimum : Fin columns → ℕ}
    (packing : FixedPacking m minimum) :
    decodePacking (encodePacking packing) = packing := by
  apply Subtype.ext
  apply Subtype.ext
  funext c
  exact (chooseEndpoints (packing.val.val c) (packing.val.property.1 c)).property.2.2

/-- The realization on admissible vertices agrees with the constrained
subcomplex in the original ambient simplex. -/
noncomputable def restrictedOrderHomeomorph {V : Type*} [Fintype V] [PartialOrder V]
    (good : V → Prop) [Fintype {x : V // good x}] [Nonempty {x : V // good x}] :
    PoolPoint {x : V // good x} ≃ₜ simplicialRealization (constrainedComplex good) := by
  classical
  let restrict (v : V) : {x : V // good x} :=
    if hv : good v then ⟨v, hv⟩ else Classical.choice inferInstance
  have restrict_val (v : V) (hv : good v) : (restrict v).val = v := by simp [restrict, hv]
  refine realizationHomeomorphOfVertexMaps (poolOrderComplex {x : V // good x})
    (constrainedComplex good) Subtype.val restrict ?_ ?_ ?_ ?_
  · intro F hF
    refine ⟨⟨hF.1.image _, ?_⟩, ?_⟩
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hF.2 a ha b hb
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact a.property
  · intro F hF
    refine ⟨hF.1.1.image _, ?_⟩
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    change (restrict a).val ≤ (restrict b).val ∨ (restrict b).val ≤ (restrict a).val
    rw [restrict_val a (hF.2 a ha), restrict_val b (hF.2 b hb)]
    exact hF.1.2 a ha b hb
  · intro F _ v _
    apply Subtype.ext
    exact restrict_val v.val v.property
  · intro F hF v hv
    exact restrict_val v (hF.2 v hv)

theorem fixedPacking_nonempty (m : ℕ) {columns : ℕ} (minimum : Fin columns → ℕ)
    (fits : (∑ c, minimum c) ≤ m) :
    Nonempty (FixedPacking m minimum) := by
  obtain ⟨packedList⟩ := exists_packed fits
  exact ⟨decodePacking packedList.val⟩

theorem fixedPacking_nullConnected (m k : ℕ) {columns : ℕ} (minimum : Fin columns → ℕ)
    (fits : (∑ c, minimum c) ≤ m) :
    NullConnectedSpace k (PoolPoint (FixedPacking m minimum)) := by
  classical
  have capacity : prefixLength minimum columns ≤ m := prefixLength_full.trans_le fits
  let final : FixedPacking m minimum := decodePacking (packed capacity)
  let vertex : PoolPoint (FixedPacking m minimum) := poolVertexPoint final
  let project (t : ℕ) : Stage m minimum t →o FixedPacking m minimum :=
    decodePacking.comp ⟨Subtype.val, fun _ _ h => h⟩
  have map_id :
      realizeOrderMap (OrderHom.id : FixedPacking m minimum →o FixedPacking m minimum) =
        ContinuousMap.id (PoolPoint (FixedPacking m minimum)) := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact stdSimplex.map_id_apply x.val
  have start :
      (realizeOrderMap ((project 0).comp (initial.comp encodePacking))).Homotopic
        (ContinuousMap.id (PoolPoint (FixedPacking m minimum))) := by
    rw [← map_id]
    apply orderMap_homotopic_of_le
    intro x
    have comparison := decodePacking.monotone (deleteZero_le (encodePacking x))
    change decodePacking (deleteZero (encodePacking x)) ≤ decodePacking (encodePacking x) at comparison
    rw [decode_encodePacking x] at comparison
    exact comparison
  have stages (t : ℕ) (ht : t ≤ columns) :
      ∃ run : FixedPacking m minimum →o Stage m minimum t,
        (realizeOrderMap ((project t).comp run)).Homotopic
          (ContinuousMap.id (PoolPoint (FixedPacking m minimum))) := by
    induction t with
    | zero =>
      exact ⟨initial.comp encodePacking, start⟩
    | succ t ih =>
      let c : Fin columns := ⟨t, by omega⟩
      obtain ⟨run, hrun⟩ := ih (by omega)
      obtain ⟨extendStep, shortenStep, hstep⟩ := greedy_step (minimum := minimum) (m := m) c
      let middle := decodePacking.comp (extendStep.comp run)
      let next := shortenStep.comp run
      have prev_le : ∀ x, ((project t).comp run) x ≤ middle x :=
        fun x => decodePacking.monotone (hstep (run x)).1
      have next_le : ∀ x, ((project (t+1)).comp next) x ≤ middle x :=
        fun x => decodePacking.monotone (hstep (run x)).2
      exact ⟨next, (orderMap_homotopic_of_le _ _ next_le).trans
        ((orderMap_homotopic_of_le _ _ prev_le).symm.trans hrun)⟩
  obtain ⟨run, hrun⟩ := stages columns le_rfl
  have final_value (x : FixedPacking m minimum) : ((project columns).comp run) x = final := by
    have compare := packed_endpoint capacity (run x)
    exact le_antisymm (decodePacking.monotone compare.1) (decodePacking.monotone compare.2)
  have constant :
      realizeOrderMap ((project columns).comp run) =
        ContinuousMap.const (PoolPoint (FixedPacking m minimum)) vertex := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change (FunOnFinite.linearMap ℝ ℝ ((project columns).comp run) x.val.val) y =
      (stdSimplex.vertex final).val y
    rw [FunOnFinite.linearMap_apply_apply]
    by_cases hy : final = y
    · simp [final_value, hy, stdSimplex.vertex_coe, Pi.single_apply, x.val.property.2]
    · simp [final_value, hy, Ne.symm hy, stdSimplex.vertex_coe, Pi.single_apply]
  rw [constant] at hrun
  obtain ⟨homotopy⟩ := hrun
  refine ⟨⟨vertex⟩, fun _ _ f => ⟨vertex, ?_⟩⟩
  exact ⟨by simpa using homotopy.symm.compContinuousMap f⟩

end FairDivision.BF.Addendum.ItemsThreePackingBase
