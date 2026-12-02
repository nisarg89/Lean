import FairDivision.Cake.Model
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic

/-! Measurable ordering of finite real vectors with fixed tie labels. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.FiniteSorting

open MeasureTheory Set
open scoped ENNReal

private def key {n k : ℕ} (observed : Fin n → ℝ) (picked : Fin n ↪ Fin k) :
    Fin n ↪ ℝ ×ₗ Fin k :=
  ⟨fun i => toLex (observed i, picked i), fun _ _ he =>
    picked.injective (congrArg (fun z => (ofLex z).2) he)⟩

private def keys {n k : ℕ} (observed : Fin n → ℝ) (picked : Fin n ↪ Fin k) :
    Finset (ℝ ×ₗ Fin k) := Finset.univ.map (key observed picked)

private def slotsToKeys {n k : ℕ} (observed : Fin n → ℝ) (picked : Fin n ↪ Fin k) :
    Fin n ≃ keys observed picked :=
  Equiv.ofBijective (fun i => ⟨key observed picked i, Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ he => (key observed picked).injective (congrArg Subtype.val he), by
      rintro ⟨z, hz⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
      exact ⟨i, rfl⟩⟩

def sortSlots {n k : ℕ} (observed : Fin n → ℝ) (picked : Fin n ↪ Fin k) : Equiv.Perm (Fin n) :=
  ((keys observed picked).orderIsoOfFin (by simp [keys])).toEquiv.trans
    (slotsToKeys observed picked).symm

/-- The concrete permutation sorts by observed cost, breaking ties by agent index. -/
theorem sortSlots_key {n k : ℕ} (observed : Fin n → ℝ) (picked : Fin n ↪ Fin k) :
    StrictMono (fun i => (toLex (observed (sortSlots observed picked i),
      picked (sortSlots observed picked i)) : ℝ ×ₗ Fin k)) := by
  let iso := (keys observed picked).orderIsoOfFin (by simp [keys] : (keys observed picked).card = n)
  have he (i : Fin n) : key observed picked (sortSlots observed picked i) = (iso i).val :=
    congrArg Subtype.val ((slotsToKeys observed picked).apply_symm_apply (iso i))
  intro i j hij
  change key observed picked (sortSlots observed picked i) <
    key observed picked (sortSlots observed picked j)
  rw [he, he]
  exact iso.strictMono hij

theorem sortSlots_cost_mono {n k : ℕ} (observed : Fin n → ℝ) (picked : Fin n ↪ Fin k) :
    Monotone (fun i => observed (sortSlots observed picked i)) := by
  intro i j hij
  have hs := (sortSlots_key observed picked).monotone hij
  rcases Prod.Lex.le_iff.mp hs with hl | ⟨he, _⟩
  · exact hl.le
  · exact he.le

/-- Inject the sorted suffix starting at rank `r` into the original bad slots. -/
theorem sorted_suffix_count {n : ℕ} (observed : Fin n → ℝ) (order : Equiv.Perm (Fin n))
    (hmono : Monotone (fun i => observed (order i))) (r : Fin n) (c : ℝ)
    (hcost : c < observed (order r)) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ i : Fin n, c < observed i → p i.val) :
    n - r.val ≤ ((Finset.range n).filter p).card := by
  rw [← Fin.card_Ici r]
  apply Finset.card_le_card_of_injOn (fun i => (order i).val)
  · intro i hi
    have hri : r ≤ i := Finset.mem_Ici.mp hi
    exact Finset.mem_filter.2
      ⟨Finset.mem_range.2 (order i).isLt, hp _ (hcost.trans_le (hmono hri))⟩
  · intro i _ j _ he
    exact order.injective (Fin.ext he)

private def probeKey {n k : ℕ} (values : Fin n → ℝ) (pick : Fin n ↪ Agent k)
    (i : Fin n) : ℝ ×ₗ Agent k :=
  toLex (values i, pick i)

private theorem probeKey_injective {n k : ℕ} (values : Fin n → ℝ) (pick : Fin n ↪ Agent k) :
    Function.Injective (probeKey values pick) :=
  fun _ _ h => pick.injective (congrArg (fun p => (ofLex p).2) h)

private theorem probeSort_unique {n k : ℕ} (values : Fin n → ℝ) (pick : Fin n ↪ Agent k)
    (s : Equiv.Perm (Fin n)) (h : StrictMono (probeKey values pick ∘ s)) :
    sortSlots values pick = s := by
  let key := probeKey values pick
  have hsorted : Monotone (key ∘ sortSlots values pick) :=
    (sortSlots_key values pick).monotone
  have h₁ := (Tuple.comp_sort_eq_comp_iff_monotone (f := key)
    (σ := sortSlots values pick)).2 hsorted
  have h₂ := (Tuple.comp_sort_eq_comp_iff_monotone (f := key) (σ := s)).2 h.monotone
  apply Equiv.ext
  intro i
  exact probeKey_injective values pick (congrFun (h₁.trans h₂.symm) i)

/-- Ranking by observed cost and then by agent label is measurable, including ties. -/
theorem measurable_probeSortSlot {n k : ℕ} (pick : Fin n ↪ Agent k) (slot : Fin n) :
    Measurable (fun values : Fin n → ℝ => sortSlots values pick slot) := by
  let chamber (s : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
    {x | StrictMono (probeKey x pick ∘ s)}
  have hchamber (s : Equiv.Perm (Fin n)) : MeasurableSet (chamber s) := by
    have he : chamber s = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
        {x : Fin n → ℝ | probeKey x pick (s i) < probeKey x pick (s j)} := by
      ext x
      simp [chamber, StrictMono]
    rw [he]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    simp only [probeKey, Prod.Lex.lt_iff, ofLex_toLex, Set.ofPred_or, Set.ofPred_and]
    have hl : MeasurableSet {x : Fin n → ℝ | x (s i) < x (s j)} :=
      measurableSet_lt (measurable_pi_apply (s i)) (measurable_pi_apply (s j))
    have heq : MeasurableSet {x : Fin n → ℝ | x (s i) = x (s j)} :=
      measurableSet_eq_fun (measurable_pi_apply (s i)) (measurable_pi_apply (s j))
    by_cases hlabel : pick (s i) < pick (s j)
    · simpa [hlabel] using hl.union heq
    · simpa [hlabel] using hl
  apply measurable_to_countable'
  intro r
  have hfiber : (fun values : Fin n → ℝ => sortSlots values pick slot) ⁻¹' {r} =
      ⋃ (s : Equiv.Perm (Fin n)) (_ : s slot = r), chamber s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, chamber, Set.mem_ofPred_eq]
    constructor
    · intro he
      exact ⟨sortSlots x pick, he, sortSlots_key x pick⟩
    · rintro ⟨s, he, hs⟩
      rw [probeSort_unique x pick s hs]
      exact he
  rw [hfiber]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => hchamber s

theorem measurable_tupleSortSlot {n : ℕ} (slot : Fin n) :
    Measurable (fun values : Fin n → ℝ => Tuple.sort values slot) := by
  have he (values : Fin n → ℝ) :
      sortSlots values (Function.Embedding.refl (Fin n)) = Tuple.sort values := by
    apply Tuple.eq_sort_iff.2
    refine ⟨sortSlots_cost_mono values _, ?_⟩
    intro i j hij hvalue
    have hstrict := sortSlots_key values (Function.Embedding.refl (Fin n)) hij
    rcases Prod.Lex.lt_iff.1 hstrict with hl | ⟨_, hr⟩
    · exact False.elim (hvalue.not_lt hl)
    · exact hr
  simpa only [he] using measurable_probeSortSlot (Function.Embedding.refl (Fin n)) slot

theorem measurable_revTupleSortSlot {n : ℕ} (slot : Fin n) :
    Measurable (fun values : Fin n → ℝ => Tuple.sort (fun i => OrderDual.toDual (values i)) slot) := by
  have he (values : Fin n → ℝ) :
      (Tuple.sort (fun i => -values i)) = Tuple.sort (fun i => OrderDual.toDual (values i)) := by
    apply Tuple.eq_sort_iff.2
    refine ⟨?_, ?_⟩
    · intro i j hij
      apply neg_le_neg_iff.1
      exact (Tuple.monotone_sort (fun i => -values i)) hij
    · intro i j hij hvalue
      exact ((Tuple.eq_sort_iff.1 rfl).2 i j hij) (congrArg Neg.neg hvalue)
  have hneg : Measurable (fun values : Fin n → ℝ => fun i => -values i) := by
    apply Measurable.of_eval
    exact fun i => (measurable_pi_apply i).neg
  simpa only [Function.comp_def, he] using (measurable_tupleSortSlot slot).comp hneg

end FairDivision.Cake.FiniteSorting
