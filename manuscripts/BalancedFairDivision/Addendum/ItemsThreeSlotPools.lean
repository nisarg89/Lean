import BalancedFairDivision.Addendum.ItemsThreeSlotAction
import FairDivision.Topology.FiniteOrderComplex.Homotopy
import BalancedFairDivision.Addendum.ItemsThreeModel
import FairDivision.Topology.NerveConnectivity.RealizationEquiv

/-! Project the persistent ordered rounding to its pools of real items and dummy credits. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeSlotPools

open ItemsThreeSlotTarget ItemsThreeSlotAction ItemsThreeModel
open FairDivision.Topology.FiniteOrderComplex FairDivision.Topology.FiniteOrderComplex
open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open scoped BigOperators

private def realPool {n m : ℕ} (x : RoundingAmbient n m) (s : Fin n) : Finset (Fin m) :=
  Finset.univ.biUnion (fun c : Slot n => x.1 (s, c))

private theorem present_slot {n m : ℕ} {x : RoundingAmbient n m} {F : Finset (Vertex n)}
    (packing : facePacking F x) {a : Vertex n} {g : Fin m} (present : g ∈ x.1 a) :
    a ∈ F := by
  by_contra absent
  rw [packing.2.1 a absent] at present
  exact Finset.notMem_empty g present

private theorem parts_disjoint {n m : ℕ} {x : RoundingAmbient n m} {F : Finset (Vertex n)}
    (allowed : Allowed F) (packing : facePacking F x) {a b : Vertex n} (different : a ≠ b) :
    Disjoint (x.1 a) (x.1 b) := by
  apply Finset.disjoint_left.mpr
  intro g ha hb
  rcases lt_trichotomy a.2 b.2 with before | same | after
  · exact (lt_irrefl g) (packing.2.2.1 a b before g ha g hb)
  · exact different (allowed.1 a (present_slot packing ha) b (present_slot packing hb) same)
  · exact (lt_irrefl g) (packing.2.2.1 b a after g hb g ha)

private theorem realPool_shape {n m : ℕ} {x : RoundingAmbient n m} {F : Finset (Vertex n)}
    (allowed : Allowed F) (packing : facePacking F x) (s : Fin n) :
    HasAtMostIntervals 2 (realPool x s) := by
  classical
  have descriptions (a : Vertex n) : ∃ I : Finset (ℕ × ℕ),
      I.card ≤ 1 ∧ x.1 a = I.biUnion (fun ab => itemInterval m ab.1 ab.2) := packing.1 a
  choose pieces pieceCount pieceEq using descriptions
  let active := F.filter (fun a => a.1 = s)
  let runs := active.biUnion pieces
  have count : runs.card ≤ 2 := by
    calc
      _ ≤ active.card * 1 :=
        Finset.card_biUnion_le_card_mul active pieces 1 (fun a _ => pieceCount a)
      _ ≤ 2 := by simpa [active] using allowed.2.1 s
  refine ⟨runs, count, ?_⟩
  ext g
  constructor
  · intro found
    obtain ⟨c, _, hit⟩ := Finset.mem_biUnion.mp found
    have activeSlot : (s, c) ∈ active :=
      Finset.mem_filter.mpr ⟨present_slot packing hit, rfl⟩
    rw [pieceEq] at hit
    obtain ⟨pair, inPieces, inside⟩ := Finset.mem_biUnion.mp hit
    exact Finset.mem_biUnion.mpr ⟨pair,
      Finset.mem_biUnion.mpr ⟨(s, c), activeSlot, inPieces⟩, inside⟩
  · intro found
    obtain ⟨pair, inRuns, inside⟩ := Finset.mem_biUnion.mp found
    obtain ⟨⟨t, c⟩, inActive, inPieces⟩ := Finset.mem_biUnion.mp inRuns
    have owner : t = s := (Finset.mem_filter.mp inActive).2
    subst t
    refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, ?_⟩
    rw [pieceEq]
    exact Finset.mem_biUnion.mpr ⟨pair, inPieces, inside⟩

private theorem realPool_card {n m : ℕ} {x : RoundingAmbient n m} {F : Finset (Vertex n)}
    (allowed : Allowed F) (packing : facePacking F x) (s : Fin n) :
    (realPool x s).card = ∑ c, (x.1 (s,c)).card := by
  have pairwise : ((Finset.univ : Finset (Slot n)) : Set (Slot n)).PairwiseDisjoint
      (fun c => x.1 (s, c)) := by
    intro c _ d _ distinct
    exact parts_disjoint allowed packing (fun h => distinct (congrArg Prod.snd h))
  exact Finset.card_biUnion pairwise

/-- Union the ordered slots of a position and retain its dummy credit. -/
def poolAt {n m : ℕ} (position : Fin n) :
    SlotTarget n m →o Pool m (upperSize n m - 1) where
  toFun x := ⟨(realPool x.val position, x.val.2 position), by
    obtain ⟨F, allowed, packing⟩ := x.property
    refine ⟨realPool_shape allowed packing position, ?_⟩
    rw [realPool_card allowed packing position]
    exact packing.2.2.2.1 position⟩
  monotone' := by
    intro x y included
    refine ⟨?_, included.2 position⟩
    intro i hi
    obtain ⟨c, present, packed⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨c, present, included.1 (position, c) packed⟩

@[simp] theorem poolAt_items {n m : ℕ} (x : SlotTarget n m) (s : Fin n) :
    (poolAt s x).val.1 = Finset.univ.biUnion (fun c : Slot n => x.val.1 (s,c)) := rfl

@[simp] theorem poolAt_credit {n m : ℕ} (x : SlotTarget n m) (s : Fin n) :
    (poolAt s x).val.2 = x.val.2 s := rfl

theorem poolAt_disjoint {n m : ℕ} (x : SlotTarget n m) {s t : Fin n} (different : s ≠ t) :
    Disjoint (poolAt s x).val.1 (poolAt t x).val.1 := by
  obtain ⟨F, allowed, packing⟩ := x.property
  apply Finset.disjoint_left.mpr
  intro g hs ht
  obtain ⟨c, _, first⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨d, _, second⟩ := Finset.mem_biUnion.mp ht
  have apart : (s, c) ≠ (t, d) := fun h => different (congrArg Prod.fst h)
  exact Finset.disjoint_left.mp (parts_disjoint allowed packing apart) first second

theorem poolAt_budget {n m : ℕ} (x : SlotTarget n m) :
    (∑ s, ((poolAt s x).val.2 : ℕ)) ≤ n * upperSize n m - m := by
  obtain ⟨_, _, packing⟩ := x.property
  exact packing.2.2.2.2

theorem poolAt_relabel {n m : ℕ} (perm : Equiv.Perm (Fin n))
    (position : Fin n) (x : SlotTarget n m) :
    poolAt (perm position) (relabelSlotTarget perm x) = poolAt position x := by
  apply Subtype.ext
  apply Prod.ext
  · simp only [poolAt_items, relabelSlotTarget_val, relabelAmbient_parts]
  · simp only [poolAt_credit, relabelSlotTarget_val, relabelAmbient_credit]

noncomputable def poolRow {n m : ℕ} (position : Fin n) :
    C(OrderPoint (SlotTarget n m), OrderPoint (Pool m (upperSize n m - 1))) :=
  realizeOrderMap (poolAt position)

theorem poolRow_relabel {n m : ℕ} (perm : Equiv.Perm (Fin n))
    (position : Fin n) (x : OrderPoint (SlotTarget n m)) :
    poolRow (perm position) (relabelSlotPoint perm x) = poolRow position x := by
  apply Subtype.ext
  simp only [poolRow, realizeOrderMap_val, relabelSlotPoint_val, stdSimplex.map_comp_apply]
  congr 1
  funext vertex
  exact poolAt_relabel perm position vertex

theorem poolRows_have_carriers {n m : ℕ} (x : OrderPoint (SlotTarget n m)) :
    ∃ (face : Fin n → OrderFace (Pool m (upperSize n m - 1)))
      (top : Fin n → Pool m (upperSize n m - 1)),
      (∀ s, poolRow s x ∈ orderCarrier (face s) ∧ top s ∈ (face s).val ∧
        ∀ p ∈ (face s).val, p ≤ top s) ∧
      (∀ s t, s ≠ t → Disjoint (top s).val.1 (top t).val.1) ∧
      (∑ s, ((top s).val.2 : ℕ)) ≤ n * upperSize n m - m := by
  classical
  let S := finiteSimplexSupport x.val
  have chain : S ∈ orderComplex (SlotTarget n m) := x.property
  obtain ⟨maximum, isMax⟩ := Finset.exists_maximal chain.1
  have dominates (v : SlotTarget n m) (hv : v ∈ S) : v ≤ maximum :=
    (chain.2 v hv maximum isMax.1).elim id (isMax.2 hv)
  let face (s : Fin n) : OrderFace (Pool m (upperSize n m - 1)) :=
    ⟨S.image (poolAt s), by
      refine ⟨chain.1.image _, ?_⟩
      intro a ha b hb
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      exact (chain.2 u hu v hv).imp (fun le => (poolAt s).monotone le)
        (fun le => (poolAt s).monotone le)⟩
  refine ⟨face, (fun s => poolAt s maximum), ?_,
    (fun _ _ different => poolAt_disjoint maximum different), poolAt_budget maximum⟩
  intro s
  refine ⟨?_, Finset.mem_image.mpr ⟨maximum, isMax.1, rfl⟩, ?_⟩
  · intro p absent
    apply coord_eq_zero_of_not_mem_support
    intro positive
    have support := FairDivision.Topology.NerveConnectivity.finiteSimplexSupport_map_subset
      (poolAt s) x.val
    exact absent (support positive)
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact (poolAt s).monotone (dominates v hv)


end FairDivision.BF.Addendum.ItemsThreeSlotPools
