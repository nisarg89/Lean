import BalancedFairDivision.Addendum.Definitions
import FairDivision.Finite.BundlePartitionAllocation
import Mathlib.Data.Fintype.Fin

/-!
# The exceptional three-position cone

Positions `0,1,2` are `a,b,c`. Labels `0,1` are the outer cuts,
`2,3` the inner cuts, and `4` the endpoint `e` of the outer core.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ThreeAgentExceptionalCone

/-- A square vertex is indexed by the outer cut given to `b` and the inner cut
given to `c`. All other cuts go to `a`, and `e` stays with `b`. -/
def squareOwner (outer inner : Fin 2) (item : Fin 5) : Fin 3 :=
  if item = 4 ∨ item.val = outer.val then 1
  else if item.val = inner.val + 2 then 2 else 0

/-- The cone transfers the endpoint to `c`, gives the outer cuts to `b`, and
gives the inner cuts to `a`. -/
def coneOwner (item : Fin 5) : Fin 3 :=
  if item.val < 2 then 1 else if item = 4 then 2 else 0

def squareCuts (outer inner : Fin 2) (pos : Fin 3) : Finset (Fin 5) :=
  Finset.univ.filter fun item => squareOwner outer inner item = pos

def coneCuts (pos : Fin 3) : Finset (Fin 5) :=
  Finset.univ.filter fun item => coneOwner item = pos

def OneClose {α : Type*} [DecidableEq α] (left right : Fin 3 → Finset α) : Prop :=
  ∀ pos, (left pos \ right pos).card ≤ 1 ∧ (right pos \ left pos).card ≤ 1

theorem square_oneClose_iff (outer inner outer' inner' : Fin 2) :
    OneClose (squareCuts outer inner) (squareCuts outer' inner') ↔
      outer = outer' ∨ inner = inner' := by
  unfold OneClose
  revert outer inner outer' inner'
  decide

theorem cone_exact_differences (outer inner : Fin 2) (pos : Fin 3) :
    (squareCuts outer inner pos \ coneCuts pos).card = 1 ∧
      (coneCuts pos \ squareCuts outer inner pos).card = 1 := by
  revert outer inner pos
  decide

theorem cut_cardinalities (outer inner : Fin 2) (pos : Fin 3) :
    (squareCuts outer inner pos).card = (if pos = 2 then 1 else 2) ∧
      (coneCuts pos).card = (squareCuts outer inner pos).card := by
  revert outer inner pos
  decide

/-- The cores exclude all five distinguished items, including the endpoint
of `b`. Thus the original whole core at `b` is `insert (item 4) (core 1)`. -/
structure CorePartition (m : ℕ) where
  item : Fin 5 ↪ Fin m
  core : Fin 3 → Finset (Fin m)
  separate : ∀ pos label, item label ∉ core pos
  uniqueCore : ∀ good, (∀ label, item label ≠ good) → ∃! pos, good ∈ core pos

variable {m : ℕ}

def place (data : CorePartition m) (owner : Fin 5 → Fin 3) (pos : Fin 3) :
    Finset (Fin m) :=
  data.core pos ∪ (Finset.univ.filter fun label => owner label = pos).map data.item

private theorem mem_place {data : CorePartition m} {owner : Fin 5 → Fin 3}
    {pos : Fin 3} {good : Fin m} : good ∈ place data owner pos ↔
      good ∈ data.core pos ∨ ∃ label, owner label = pos ∧ data.item label = good := by
  simp [place, Finset.mem_map]

theorem place_complete (data : CorePartition m) (owner : Fin 5 → Fin 3) :
    ∃ allocation : Allocation 3 m, ∀ pos, bundle allocation pos = place data owner pos := by
  apply Finite.exists_allocation_of_disjoint_cover
  · intro left right different
    apply Finset.disjoint_left.mpr
    intro good hl hr
    rcases mem_place.mp hl with hl | ⟨label, hleft, rfl⟩
    · rcases mem_place.mp hr with hr | ⟨label, _, rfl⟩
      · have outside : ∀ label, data.item label ≠ good := by
          intro label h
          exact data.separate left label (h.symm ▸ hl)
        obtain ⟨pos, _, unique⟩ := data.uniqueCore good outside
        exact different ((unique left hl).trans (unique right hr).symm)
      · exact data.separate left label hl
    · rcases mem_place.mp hr with hr | ⟨other, hright, eq⟩
      · exact data.separate right label hr
      · have same := data.item.injective eq
        exact different (hleft.symm.trans (same ▸ hright))
  · ext good
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases special : ∃ label, data.item label = good
    · obtain ⟨label, eq⟩ := special
      exact ⟨owner label, mem_place.mpr (Or.inr ⟨label, rfl, eq⟩)⟩
    · obtain ⟨pos, hp, _⟩ := data.uniqueCore good (fun label eq => special ⟨label, eq⟩)
      exact ⟨pos, mem_place.mpr (Or.inl hp)⟩

private theorem core_disjoint_map (data : CorePartition m) (pos : Fin 3)
    (labels : Finset (Fin 5)) : Disjoint (data.core pos) (labels.map data.item) := by
  apply Finset.disjoint_left.mpr
  intro good hc hs
  obtain ⟨label, _, rfl⟩ := Finset.mem_map.mp hs
  exact data.separate pos label hc

private theorem core_union_sdiff {α : Type*} [DecidableEq α] (core left right : Finset α)
    (sep : Disjoint core left) : (core ∪ left) \ (core ∪ right) = left \ right := by
  ext good
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  constructor
  · rintro ⟨hc | hl, hn, hr⟩
    · exact (hn hc).elim
    · exact ⟨hl, hr⟩
  · rintro ⟨hl, hr⟩
    exact ⟨Or.inr hl, fun hc => Finset.disjoint_left.mp sep hc hl, hr⟩

private theorem place_sdiff_card (data : CorePartition m) (left right : Fin 5 → Fin 3)
    (pos : Fin 3) : (place data left pos \ place data right pos).card =
      ((Finset.univ.filter fun label => left label = pos) \
        (Finset.univ.filter fun label => right label = pos)).card := by
  unfold place
  rw [core_union_sdiff _ _ _ (core_disjoint_map data pos _), ← Finset.map_sdiff,
    Finset.card_map]

theorem square_bundles_oneClose_iff (data : CorePartition m)
    (outer inner outer' inner' : Fin 2) :
    OneClose (place data (squareOwner outer inner)) (place data (squareOwner outer' inner')) ↔
      outer = outer' ∨ inner = inner' := by
  simpa only [OneClose, place_sdiff_card, squareCuts] using
    square_oneClose_iff outer inner outer' inner'

theorem cone_bundles_exact_differences (data : CorePartition m)
    (outer inner : Fin 2) (pos : Fin 3) :
    (place data (squareOwner outer inner) pos \ place data coneOwner pos).card = 1 ∧
      (place data coneOwner pos \ place data (squareOwner outer inner) pos).card = 1 := by
  simpa only [place_sdiff_card, squareCuts, coneCuts] using cone_exact_differences outer inner pos

theorem cone_preserves_bundle_cards (data : CorePartition m) (outer inner : Fin 2)
    (pos : Fin 3) : (place data coneOwner pos).card =
      (place data (squareOwner outer inner) pos).card := by
  simp only [place, Finset.card_union_of_disjoint (core_disjoint_map data pos _),
    Finset.card_map]
  exact congrArg (fun count => (data.core pos).card + count) (cut_cardinalities outer inner pos).2

/-- Finite index hypotheses for the five runs `b,a,c,a,b`. The cut items occur
in order `0,2,3,1`. The outer core has already set aside its global endpoint. -/
structure IntervalAssumptions (data : CorePartition m) : Prop where
  ordered : (data.item 0).val < (data.item 2).val ∧
    (data.item 2).val < (data.item 3).val ∧ (data.item 3).val < (data.item 1).val
  endpoint : ((data.item 4).val = 0 ∧ 0 < (data.item 0).val) ∨
    ((data.item 4).val + 1 = m ∧ (data.item 1).val + 1 < m)
  coreA : data.core 0 = itemInterval m ((data.item 0).val + 1) (data.item 2).val ∪
    itemInterval m ((data.item 3).val + 1) (data.item 1).val
  coreB : data.core 1 = (itemInterval m 0 (data.item 0).val ∪
    itemInterval m ((data.item 1).val + 1) m).erase (data.item 4)
  coreC : data.core 2 = itemInterval m ((data.item 2).val + 1) (data.item 3).val

private theorem two_intervals_of_union {pieces : Finset (Fin m)}
    {start stop start' stop' : ℕ}
    (eq : pieces = itemInterval m start stop ∪ itemInterval m start' stop') :
    HasAtMostIntervals 2 pieces := by
  refine ⟨{(start, stop), (start', stop')}, ?_, ?_⟩
  · simpa only [Finset.card_singleton] using
      (Finset.card_insert_le (start, stop) ({(start', stop')} : Finset (ℕ × ℕ)))
  · simpa only [Finset.biUnion_insert, Finset.singleton_biUnion] using eq

private theorem cone_placeA (data : CorePartition m) :
    place data coneOwner 0 = data.core 0 ∪ {data.item 2, data.item 3} := by
  have cuts : coneCuts 0 = {2, 3} := by decide
  change data.core 0 ∪ (coneCuts 0).map data.item = _
  rw [cuts, Finset.map_insert, Finset.map_singleton]

private theorem cone_placeB (data : CorePartition m) :
    place data coneOwner 1 = data.core 1 ∪ {data.item 0, data.item 1} := by
  have cuts : coneCuts 1 = {0, 1} := by decide
  change data.core 1 ∪ (coneCuts 1).map data.item = _
  rw [cuts, Finset.map_insert, Finset.map_singleton]

private theorem cone_placeC (data : CorePartition m) :
    place data coneOwner 2 = data.core 2 ∪ {data.item 4} := by
  have cuts : coneCuts 2 = {4} := by decide
  change data.core 2 ∪ (coneCuts 2).map data.item = _
  rw [cuts, Finset.map_singleton]

theorem cone_hasAtMostTwoIntervals (data : CorePartition m)
    (geometry : IntervalAssumptions data) (pos : Fin 3) :
    HasAtMostIntervals 2 (place data coneOwner pos) := by
  obtain ⟨outerInner, innerInner, innerOuter⟩ := geometry.ordered
  fin_cases pos
  · change HasAtMostIntervals 2 (place data coneOwner 0)
    rw [cone_placeA, geometry.coreA]
    apply two_intervals_of_union (start := (data.item 0).val + 1)
      (stop := (data.item 2).val + 1) (start' := (data.item 3).val)
      (stop' := (data.item 1).val)
    ext good
    simp only [itemInterval, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  · change HasAtMostIntervals 2 (place data coneOwner 1)
    rw [cone_placeB, geometry.coreB]
    rcases geometry.endpoint with ⟨first, before⟩ | ⟨last, after⟩
    · apply two_intervals_of_union (start := 1) (stop := (data.item 0).val + 1)
        (start' := (data.item 1).val) (stop' := m)
      ext good
      have bound := good.isLt
      simp only [itemInterval, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    · apply two_intervals_of_union (start := 0) (stop := (data.item 0).val + 1)
        (start' := (data.item 1).val) (stop' := m - 1)
      ext good
      have bound := good.isLt
      simp only [itemInterval, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
  · change HasAtMostIntervals 2 (place data coneOwner 2)
    rw [cone_placeC, geometry.coreC]
    apply two_intervals_of_union (start := (data.item 2).val + 1) (stop := (data.item 3).val)
      (start' := (data.item 4).val) (stop' := (data.item 4).val + 1)
    ext good
    simp only [itemInterval, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff]
    omega


end FairDivision.BF.Addendum.ThreeAgentExceptionalCone
