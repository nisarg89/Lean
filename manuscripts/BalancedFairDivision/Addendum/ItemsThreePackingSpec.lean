import BalancedFairDivision.Addendum.ItemsThreeModel
import BalancedFairDivision.Addendum.ItemsThreePoolRealization
import Mathlib.Order.Extension.Linear

/-! Fixed-credit packing subcomplexes and the adjacent-split overlap identity. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreePackingSpec

open ItemsThreePoolRealization
open FairDivision.Topology.NerveConnectivity
open scoped BigOperators

/-- Restrict an order complex to the vertices satisfying a predicate. -/
def constrainedComplex {V : Type*} [Preorder V] (good : V → Prop) :
    PreAbstractSimplicialComplex V where
  faces := {face | face ∈ poolOrderComplex V ∧ ∀ v ∈ face, good v}
  isRelLowerSet_faces := by
    intro face hface
    refine ⟨hface.1.1, ?_⟩
    intro smaller hsubset hnonempty
    exact ⟨((poolOrderComplex V).isRelLowerSet_faces hface.1).2 hsubset hnonempty,
      fun v hv => hface.2 v (hsubset hv)⟩

/-- Normalized columns store the item sets, identifying every empty interval. -/
abbrev OrderedColumns (m columns : ℕ) :=
  {parts : Fin columns → Finset (Fin m) //
    (∀ c, HasAtMostIntervals 1 (parts c)) ∧
    (∀ c c', c < c' → ∀ a ∈ parts c, ∀ b ∈ parts c', a < b)}

noncomputable instance {m columns : ℕ} : Fintype (OrderedColumns m columns) :=
  Fintype.ofFinite _

/-- Single-column minima and quotas on disjoint pairs of unassigned columns. -/
structure PackingSpec (columns : ℕ) where
  minimum : Fin columns → ℕ
  pairs : Finset (Fin columns × Fin columns)
  quota : Fin columns × Fin columns → ℕ
  nondegenerate : ∀ p ∈ pairs, p.1 ≠ p.2
  disjoint : ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q →
    Disjoint ({p.1, p.2} : Finset (Fin columns)) {q.1, q.2}
  min_zero : ∀ p ∈ pairs, minimum p.1 = 0 ∧ minimum p.2 = 0

def totalMinimum {columns : ℕ} (problem : PackingSpec columns) : ℕ :=
  (∑ c, problem.minimum c) + ∑ p ∈ problem.pairs, problem.quota p

def packingComplex (m : ℕ) {columns : ℕ} (problem : PackingSpec columns) :
    PreAbstractSimplicialComplex (OrderedColumns m columns) :=
  constrainedComplex fun x =>
    (∀ c, problem.minimum c ≤ (x.val c).card) ∧
    ∀ p ∈ problem.pairs, problem.quota p ≤ (x.val p.1).card + (x.val p.2).card

/-- Replace one pair quota by two fixed minima. -/
noncomputable def resolvePair {columns : ℕ} (problem : PackingSpec columns)
    (p : Fin columns × Fin columns) (hp : p ∈ problem.pairs) (a b : ℕ) :
    PackingSpec columns where
  minimum := fun c => if c = p.1 then a else if c = p.2 then b else problem.minimum c
  pairs := problem.pairs.erase p
  quota := problem.quota
  nondegenerate q hq := problem.nondegenerate q (Finset.mem_of_mem_erase hq)
  disjoint c hc d hd hcd :=
    problem.disjoint c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd) hcd
  min_zero := by
    intro q hq
    obtain ⟨different, hmem⟩ := Finset.mem_erase.mp hq
    have hdisjoint := Finset.disjoint_left.mp (problem.disjoint p hp q hmem different.symm)
    have different_of_mem (c : Fin columns) (hc : c ∈ ({q.1, q.2} : Finset (Fin columns))) :
        c ≠ p.1 ∧ c ≠ p.2 := by
      constructor <;> rintro rfl
      · exact hdisjoint (by simp) hc
      · exact hdisjoint (by simp) hc
    have first := different_of_mem q.1 (by simp)
    have second := different_of_mem q.2 (by simp)
    exact ⟨by simpa [first.1, first.2] using (problem.min_zero q hmem).1,
      by simpa [second.1, second.2] using (problem.min_zero q hmem).2⟩

theorem resolve_minimum_total {columns : ℕ} (problem : PackingSpec columns)
    (p : Fin columns × Fin columns) (hp : p ∈ problem.pairs) (a b : ℕ) :
    totalMinimum (resolvePair problem p hp a b) + problem.quota p =
      totalMinimum problem + a + b := by
  classical
  have hzero := problem.min_zero p hp
  have hne := problem.nondegenerate p hp
  have minimum_eq (c : Fin columns) :
      (resolvePair problem p hp a b).minimum c =
        problem.minimum c + (if c = p.1 then a else 0) + (if c = p.2 then b else 0) := by
    by_cases heq : c = p.1
    · subst c
      simp [resolvePair, hzero.1, hne]
    · by_cases heq' : c = p.2
      · subst c
        simp [resolvePair, hzero.2, hne.symm]
      · simp [resolvePair, heq, heq']
  have sum_minimum :
      (∑ c, (resolvePair problem p hp a b).minimum c) = (∑ c, problem.minimum c) + a + b := by
    simp [minimum_eq, Finset.sum_add_distrib]
  have sum_quota :
      (∑ q ∈ problem.pairs.erase p, problem.quota q) + problem.quota p =
        ∑ q ∈ problem.pairs, problem.quota q :=
    Finset.sum_erase_add _ _ hp
  unfold totalMinimum
  rw [sum_minimum]
  change ((∑ c, problem.minimum c) + a + b) +
      (∑ q ∈ problem.pairs.erase p, problem.quota q) + problem.quota p =
    (∑ c, problem.minimum c) + (∑ q ∈ problem.pairs, problem.quota q) + a + b
  omega

private theorem resolved_vertex_iff {m columns : ℕ} (problem : PackingSpec columns)
    (p : Fin columns × Fin columns) (hp : p ∈ problem.pairs) (a b : ℕ)
    (v : OrderedColumns m columns) :
    ((∀ c, (resolvePair problem p hp a b).minimum c ≤ (v.val c).card) ∧
      ∀ q ∈ (resolvePair problem p hp a b).pairs,
        (resolvePair problem p hp a b).quota q ≤ (v.val q.1).card + (v.val q.2).card) ↔
    ((∀ c, problem.minimum c ≤ (v.val c).card) ∧
      (∀ q ∈ problem.pairs.erase p, problem.quota q ≤ (v.val q.1).card + (v.val q.2).card) ∧
      a ≤ (v.val p.1).card ∧ b ≤ (v.val p.2).card) := by
  have zeros := problem.min_zero p hp
  have hne := problem.nondegenerate p hp
  constructor
  · rintro ⟨single, pairs⟩
    refine ⟨?_, pairs, ?_, ?_⟩
    · intro c
      by_cases first : c = p.1
      · simp [first, zeros.1]
      · by_cases second : c = p.2
        · simp [second, zeros.2]
        · simpa [resolvePair, first, second] using single c
    · simpa [resolvePair] using single p.1
    · simpa [resolvePair, hne.symm] using single p.2
  · rintro ⟨single, pairs, ha, hb⟩
    refine ⟨?_, pairs⟩
    intro c
    by_cases first : c = p.1
    · simpa [resolvePair, first] using ha
    · by_cases second : c = p.2
      · simpa [resolvePair, first, second, hne.symm] using hb
      · simpa [resolvePair, first, second] using single c

private theorem least_of_chain {V : Type*} [PartialOrder V] {F : Finset V}
    (hF : F ∈ poolOrderComplex V) : ∃ v ∈ F, ∀ w ∈ F, v ≤ w := by
  classical
  obtain ⟨v, hv, hleast⟩ := Finset.exists_min_image F (toLinearExtension : V → LinearExtension V) hF.1
  refine ⟨v, hv, fun w hw => ?_⟩
  rcases hF.2 v hv w hw with h | h
  · exact h
  · have equal : toLinearExtension v = toLinearExtension w :=
      le_antisymm (hleast w hw) (toLinearExtension.monotone h)
    exact le_of_eq (show v = w from equal)

private theorem mem_iSup_iff {I V : Type*} (C : I → PreAbstractSimplicialComplex V)
    (F : Finset V) : F ∈ (⨆ i, C i) ↔ ∃ i, F ∈ C i := by
  change F ∈ (⋃ K ∈ Set.range C, K.faces) ↔ ∃ i, F ∈ (C i).faces
  simp

/-- A split feasible at the least vertex stays feasible along its chain. -/
theorem packingComplex_resolve_cover (m : ℕ) {columns : ℕ} (problem : PackingSpec columns)
    (p : Fin columns × Fin columns) (hp : p ∈ problem.pairs) :
    packingComplex m problem =
      ⨆ a : Fin (problem.quota p + 1),
        packingComplex m (resolvePair problem p hp a (problem.quota p - a)) := by
  classical
  ext F
  change F ∈ packingComplex m problem ↔ F ∈
    (⨆ a : Fin (problem.quota p + 1),
      packingComplex m (resolvePair problem p hp a (problem.quota p - a)))
  rw [mem_iSup_iff]
  constructor
  · rintro ⟨hchain, hstock⟩
    obtain ⟨v, hv, hleast⟩ := least_of_chain hchain
    let a : Fin (problem.quota p + 1) := ⟨min (problem.quota p) (v.val p.1).card, by omega⟩
    have ha : (a : ℕ) ≤ (v.val p.1).card := min_le_right _ _
    have hb : problem.quota p - a ≤ (v.val p.2).card := by
      have enough := (hstock v hv).2 p hp
      dsimp [a]
      omega
    refine ⟨a, hchain, ?_⟩
    intro w hw
    apply (resolved_vertex_iff problem p hp a (problem.quota p - a) w).2
    refine ⟨(hstock w hw).1, fun q hq => (hstock w hw).2 q (Finset.mem_of_mem_erase hq),
      ha.trans (Finset.card_le_card (hleast w hw p.1)),
      hb.trans (Finset.card_le_card (hleast w hw p.2))⟩
  · rintro ⟨a, hchain, hstock⟩
    refine ⟨hchain, fun w hw => ?_⟩
    obtain ⟨single, others, first, second⟩ :=
      (resolved_vertex_iff problem p hp a (problem.quota p - a) w).1 (hstock w hw)
    refine ⟨single, fun q hq => ?_⟩
    by_cases equal : q = p
    · subst q
      have hbound := a.isLt
      omega
    · exact others q (Finset.mem_erase.mpr ⟨equal, hq⟩)

/-- Earlier splits overlap the new one exactly along the immediately preceding split. -/
theorem packingComplex_prefix_overlap (m : ℕ) {columns : ℕ} (problem : PackingSpec columns)
    (p : Fin columns × Fin columns) (hp : p ∈ problem.pairs)
    {a : ℕ} (ha : 0 < a) (bound : a ≤ problem.quota p) :
    packingComplex m (resolvePair problem p hp a (problem.quota p - a)) ⊓
        (⨆ i : Fin a, packingComplex m (resolvePair problem p hp i (problem.quota p - i))) =
      packingComplex m (resolvePair problem p hp a (problem.quota p - a + 1)) := by
  classical
  ext F
  change
    (F ∈ packingComplex m (resolvePair problem p hp a (problem.quota p - a)) ∧
      F ∈ (⨆ i : Fin a, packingComplex m (resolvePair problem p hp i (problem.quota p - i)))) ↔ _
  rw [mem_iSup_iff]
  constructor
  · rintro ⟨⟨hchain, current⟩, i, _, earlier⟩
    refine ⟨hchain, fun w hw => ?_⟩
    have old := (resolved_vertex_iff problem p hp i (problem.quota p - i) w).1 (earlier w hw)
    obtain ⟨single, other, first, _⟩ :=
      (resolved_vertex_iff problem p hp a (problem.quota p - a) w).1 (current w hw)
    exact (resolved_vertex_iff problem p hp a _ w).2 ⟨single, other, first, by
      have earlierSize := old.2.2.2
      have hi := i.isLt
      omega⟩
  · rintro ⟨hchain, overlap⟩
    let i : Fin a := ⟨a - 1, by omega⟩
    have data (w : OrderedColumns m columns) (hw : w ∈ F) :=
      (resolved_vertex_iff problem p hp a (problem.quota p - a + 1) w).1 (overlap w hw)
    refine ⟨⟨hchain, fun w hw => ?_⟩, i, hchain, fun w hw => ?_⟩
    · obtain ⟨single, other, first, second⟩ := data w hw
      exact (resolved_vertex_iff problem p hp a _ w).2 ⟨single, other, first, by omega⟩
    · obtain ⟨single, other, first, second⟩ := data w hw
      apply (resolved_vertex_iff problem p hp i _ w).2
      refine ⟨single, other, ?_, ?_⟩ <;> dsimp [i] <;> omega

end FairDivision.BF.Addendum.ItemsThreePackingSpec
