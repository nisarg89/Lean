import FairDivision.Finite.OrderedRounding
import FairDivision.Topology.OrderedIntervalPacking.Spec
import Mathlib.Combinatorics.Colex

/-! The maximal-credit cover of the actual rounding complex. -/

set_option autoImplicit false

namespace FairDivision.Topology.OrderedIntervalPacking.CreditShelling

open FairDivision.Finite.OrderedRounding FairDivision.Topology.OrderedIntervalPacking.Spec FairDivision.Topology.FiniteOrderComplex
open scoped BigOperators

def roundingCredits {n m columns short dummy : ℕ} {label : Fin columns → Fin n}
    (x : OrderedRounding m short dummy label) : Finset (Fin n) :=
  Finset.univ.filter (fun s => x.val.2 s = 1)

theorem roundingCredits_card_eq_sum {n m columns short dummy : ℕ}
    {label : Fin columns → Fin n} (x : OrderedRounding m short dummy label) :
    (roundingCredits x).card = ∑ s, (x.val.2 s : ℕ) := by
  classical
  rw [roundingCredits, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro s _
  generalize x.val.2 s = credit
  fin_cases credit <;> decide

theorem roundingCredits_mono {n m columns short dummy : ℕ} {label : Fin columns → Fin n} :
    Monotone (roundingCredits (m := m) (short := short) (dummy := dummy) (label := label)) := by
  intro first second included s hs
  have positive : first.val.2 s = 1 := (Finset.mem_filter.mp hs).2
  have comparison : (first.val.2 s).val ≤ (second.val.2 s).val := included.2 s
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
  have bound := (second.val.2 s).isLt
  rw [positive] at comparison
  change (second.val.2 s).val = 1
  omega

def lowerCreditComplex {n m columns short dummy : ℕ} (label : Fin columns → Fin n)
    (T : Finset (Fin n)) : PreAbstractSimplicialComplex (OrderedRounding m short dummy label) :=
  constrainedComplex fun x => roundingCredits x ⊆ T

theorem lowerCreditComplex_mono {n m columns short dummy : ℕ} (label : Fin columns → Fin n) :
    Monotone (lowerCreditComplex (m := m) (short := short) (dummy := dummy) label) := by
  intro S T hST F hF
  exact ⟨hF.1, fun x hx => (hF.2 x hx).trans hST⟩

theorem lowerCreditComplex_inter {n m columns short dummy : ℕ} (label : Fin columns → Fin n)
    (S T : Finset (Fin n)) :
    lowerCreditComplex (m := m) (short := short) (dummy := dummy) label S ⊓
      lowerCreditComplex (m := m) (short := short) (dummy := dummy) label T =
    lowerCreditComplex (m := m) (short := short) (dummy := dummy) label (S ∩ T) := by
  classical
  ext F
  change
    ((F ∈ orderComplex _) ∧ (∀ x ∈ F, roundingCredits x ⊆ S)) ∧
      ((F ∈ orderComplex _) ∧ (∀ x ∈ F, roundingCredits x ⊆ T)) ↔
    (F ∈ orderComplex _) ∧ (∀ x ∈ F, roundingCredits x ⊆ S ∩ T)
  constructor
  · rintro ⟨⟨hchain, hleft⟩, _, hright⟩
    exact ⟨hchain, fun x hx => Finset.subset_inter (hleft x hx) (hright x hx)⟩
  · rintro ⟨hchain, h⟩
    exact ⟨⟨hchain, fun x hx => (h x hx).trans Finset.inter_subset_left⟩,
      ⟨hchain, fun x hx => (h x hx).trans Finset.inter_subset_right⟩⟩

/-- Every chain belongs to one maximal-credit member of the cover. -/
theorem lowerCreditComplex_cover {n m columns short dummy : ℕ} (hd : dummy ≤ n)
    (label : Fin columns → Fin n) :
    orderComplex (OrderedRounding m short dummy label) =
      ⨆ T : {T : Finset (Fin n) // T.card = dummy}, lowerCreditComplex label T.val := by
  classical
  ext F
  change F ∈ orderComplex _ ↔ F ∈ (⋃ C ∈ Set.range (fun T :
    {T : Finset (Fin n) // T.card = dummy} =>
      lowerCreditComplex (m := m) (short := short) label T.val), C.faces)
  simp only [Set.mem_iUnion, Set.mem_range]
  constructor
  · intro hF
    obtain ⟨x, hx, largest⟩ := Finset.exists_max_image F
      (fun y => toColex (roundingCredits y)) hF.1
    have top_credits (y) (hy : y ∈ F) : roundingCredits y ⊆ roundingCredits x := by
      rcases hF.2 y hy x hx with h | h
      · exact roundingCredits_mono h
      · have reverse := roundingCredits_mono h
        have equal : roundingCredits y = roundingCredits x := by
          have hcolex : toColex (roundingCredits x) ≤ toColex (roundingCredits y) :=
            Finset.Colex.toColex_mono reverse
          exact toColex.injective (le_antisymm (largest y hy) hcolex)
        exact equal.subset
    have sized : (roundingCredits x).card ≤ dummy := by
      rw [roundingCredits_card_eq_sum]
      exact x.property.2.2.2
    obtain ⟨T, hXT, _, hcard⟩ := Finset.exists_subsuperset_card_eq (n := dummy)
      (Finset.subset_univ (roundingCredits x))
      sized
      (by simpa using hd)
    exact ⟨lowerCreditComplex label T, ⟨⟨T, hcard⟩, rfl⟩,
      ⟨hF, fun y hy => (top_credits y hy).trans hXT⟩⟩
  · rintro ⟨_, ⟨T, rfl⟩, hF⟩
    exact hF.1

/-- An earlier maximal credit set has its overlap contained in a ridge
that is itself shared with another earlier maximal credit set. -/
theorem earlier_credit_ridge {n : ℕ} {S T : Finset (Fin n)} (equalSize : S.card = T.card)
    (earlier : toColex S < toColex T) :
    ∃ a ∈ T, ∃ U : Finset (Fin n), U.card = T.card ∧ toColex U < toColex T ∧
      U ∩ T = T.erase a ∧ S ∩ T ⊆ T.erase a := by
  classical
  obtain ⟨a, ha, avoidS, dominates⟩ := Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mp earlier
  have not_subset : ¬ S ⊆ T := by
    intro inclusion
    have equal : S = T := Finset.eq_of_subset_of_card_le inclusion equalSize.ge
    exact avoidS (equal.symm ▸ ha)
  obtain ⟨b, hb, avoidT⟩ := Finset.not_subset.mp not_subset
  let U := insert b (T.erase a)
  have new_card : U.card = T.card := by
    change (insert b (T.erase a)).card = T.card
    rw [Finset.card_insert_of_notMem (fun h => avoidT (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem ha]
    have positive := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  refine ⟨a, ha, U, new_card, ?_, ?_, ?_⟩
  · apply Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mpr
    refine ⟨a, ha, ?_, ?_⟩
    · intro mem
      rcases Finset.mem_insert.mp mem with equal | belongs
      · exact avoidT (equal ▸ ha)
      · exact (Finset.mem_erase.mp belongs).1 rfl
    · intro c mem outside
      rcases Finset.mem_insert.mp mem with rfl | belongs
      · exact dominates _ hb avoidT
      · exact (outside (Finset.mem_of_mem_erase belongs)).elim
  · ext c
    simp only [U, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | h, hc⟩
      · exact (avoidT hc).elim
      · exact h
    · exact fun h => ⟨Or.inr h, h.2⟩
  · intro c hc
    have inside := Finset.mem_inter.mp hc
    exact Finset.mem_erase.mpr ⟨fun equal => avoidS (equal ▸ inside.1), inside.2⟩

end FairDivision.Topology.OrderedIntervalPacking.CreditShelling
