import SantaClaus.Algorithm.Augment
import SantaClaus.Algorithm.RoundInvariant

/-! The state after t completed rounds. Small bundles and the big matching
are partial allocations with disjoint goods and disjoint recipients. -/
noncomputable section
namespace SantaClaus
open Augment
open scoped Classical

structure Round (s : ExchangeInput) (B : Alloc s.I) (t : ℕ) : Prop where
  outside : ∀ i g, B g = some i → s.M g = none
  small : ∀ i g, B g = some i → s.I.v i g < 1 / (lossSC s.I.n s.h : ℚ)
  separate : Disjoint (Owners s.M) (Owners B)
  uncovered : s.R = (Owners s.M ∪ Owners B)ᶜ
  value : ∀ i ∈ Owners B, 0 < t ∧ roundFloor s.I.n s.h t ≤ util s.I B i

def Round.bits (s : ExchangeInput) (B : Alloc s.I) : Word :=
  pack [out s.I s.M,out s.I B,setBitsSC s.R]

def Round.join (s : ExchangeInput) (B : Alloc s.I) : Alloc s.I :=
  fun g => if s.M g = none then B g else s.M g

variable {s : ExchangeInput} {B : Alloc s.I} {t : ℕ}

theorem Round.count (h : Round s B t) :
    (Owners s.M).card + (Owners B).card + s.R.card = s.I.n := by
  rw [← Finset.card_union_of_disjoint h.separate,h.uncovered,Finset.card_add_card_compl,
    Fintype.card_fin]

theorem Round.clear (h : Round s B t) {i : Fin s.I.n} (hi : i ∈ Owners B) :
    i ∉ Owners s.M ∪ s.R := by
  rw [h.uncovered,Finset.mem_union,Finset.mem_compl,Finset.mem_union]
  exact fun hu => hu.elim (fun ho => Finset.disjoint_left.mp h.separate ho hi)
    (fun hn => hn (.inr hi))

theorem Round.start (s : ExchangeInput) (hr : s.R = (Owners s.M)ᶜ) :
    Round s (fun _ => none) 0 := by
  have he : Owners (I := s.I) (fun _ => none) = ∅ := by ext; simp [Owners]
  constructor
  · simp
  · simp
  · simp [he]
  · simpa only [he,Finset.union_empty] using hr
  · simp [he]

theorem Round.join_util (h : Round s B t) (i : Fin s.I.n) :
    util s.I (Round.join s B) i = util s.I s.M i + util s.I B i := by
  rw [util,util,util,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : s.M g = none
  · simp [Round.join,hg]
  · have hx : B g ≠ some i := fun hh => hg (h.outside i g hh)
    simp [Round.join,hg,hx]

theorem Round.finish (h : Round s B t) (ht : t ≤ 4 * roundsLog s.I.n)
    (hr : s.R.card = 0) :
    1 / (lossSC s.I.n s.h : ℚ) ≤ score s.I (Round.join s B) := by
  have hr' := Finset.card_eq_zero.mp hr
  have hn (a : Alloc s.I) (i : Fin s.I.n) (g : Fin s.I.m) :
      0 ≤ if a g = some i then s.I.v i g else 0 := by
    split
    · exact s.I.nonneg _ _
    · exact le_rfl
  refine (Finset.le_inf'_iff _ _).mpr fun i _ => ?_
  rw [h.join_util]
  have hi : i ∈ Owners s.M ∪ Owners B := by
    by_contra he
    have hx := Finset.mem_compl.mpr he
    rw [← h.uncovered,hr'] at hx
    exact Finset.notMem_empty i hx
  rcases Finset.mem_union.mp hi with ho|hb
  · obtain ⟨g,hg⟩ := (Augment.mem _ _).mp ho
    refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun k _ => hn B i k)
    have hx := Finset.single_le_sum
      (f := fun k => if s.M k = some i then s.I.v i k else 0)
      (fun k _ => hn s.M i k) (Finset.mem_univ g)
    rw [ite_eq_left hg] at hx
    exact (s.big i g hg).trans hx
  · obtain ⟨hp,hb'⟩ := h.value i hb
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun k _ => hn s.M i k)
      ((roundFloor_gt hp ht).le.trans hb')

end SantaClaus
