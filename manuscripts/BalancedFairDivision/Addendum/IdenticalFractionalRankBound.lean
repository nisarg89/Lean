import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-! Exact residual rank arithmetic for an overlap vector, independent of its threshold fiber. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.BF.Addendum.IdenticalFractionalRankBound

variable {Item : Type*}

def ones (x : Item → ℝ) : Set Item := {i | x i = 1}

abbrev Fractional (x : Item → ℝ) := {i : Item // 0 < x i ∧ x i < 1}

/-- The dummy can contribute at most one additional fractional coordinate. The same bound
applies when the dummy is absent, represented by giving `none` weight zero. -/
theorem card_fractional_option_le_five [Fintype Item] (x : Option Item → ℝ)
    [Fintype (Fractional x)]
    (hreal : (@Finset.filter Item (fun i => 0 < x (some i) ∧ x (some i) < 1)
      (Classical.decPred _) Finset.univ).card ≤ 4) :
    Fintype.card (Fractional x) ≤ 5 := by
  classical
  let p (i : Item) := 0 < x (some i) ∧ x (some i) < 1
  let s := @Finset.filter Item p (Classical.decPred p) Finset.univ
  let f (i : Fractional x) : Option ↥s :=
    match h : i.val with
    | none => none
    | some j =>
      some ⟨j, (@Finset.mem_filter Item p (Classical.decPred p) Finset.univ j).mpr
        ⟨Finset.mem_univ j, show 0 < x (some j) ∧ x (some j) < 1 from h ▸ i.property⟩⟩
  have recover (i : Fractional x) : Option.map Subtype.val (f i) = i.val := by
    rcases i with ⟨(_ | j), hj⟩ <;> rfl
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    rw [← recover i, ← recover j, hij]
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_option, Fintype.card_coe] at hcard
  exact hcard.trans (Nat.add_le_add_right hreal 1)

/-- The fixed ones and the strictly fractional coordinates account for the entire mass. -/
theorem sum_eq_ones_add_fractional [Fintype Item] (x : Item → ℝ)
    [Fintype (Fractional x)] (hunit : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    (∑ i, x i) = ((ones x).ncard : ℝ) + ∑ i : Fractional x, x i.val := by
  classical
  let s : Finset Item := Finset.univ.filter fun i => x i = 1
  have hs : s = ((ones x).toFinite).toFinset := by
    ext i
    simp [s, ones]
  have hones : (∑ i, if x i = 1 then (1 : ℝ) else 0) = ((ones x).ncard : ℝ) := by
    rw [← Finset.sum_filter]
    change (∑ _i ∈ s, (1 : ℝ)) = _
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hs, ← Set.ncard_eq_toFinset_card]
  have hfrac : (∑ i, if 0 < x i ∧ x i < 1 then x i else 0) =
      ∑ i : Fractional x, x i.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) x
  rw [← hones, ← hfrac, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hunit i with ⟨h0, h1⟩
  by_cases hi : x i = 1
  · simp [hi]
  · have hlt : x i < 1 := lt_of_le_of_ne h1 hi
    by_cases hp : 0 < x i
    · simp [hi, hlt, hp]
    · have hz : x i = 0 := le_antisymm (le_of_not_gt hp) h0
      simp [hz]

/-- With at most five free coordinates, the residual rank is at most two, or its corank
is. Rank zero for the empty face is kept separate from the strict small-rank case. -/
theorem fractional_rank_bound_of_card_le_five [Fintype Item] (x : Item → ℝ)
    [Fintype (Fractional x)] (q : ℕ) (hunit : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (htotal : ∑ i, x i = (q : ℝ)) (hcard : Fintype.card (Fractional x) ≤ 5) :
    let r := q - (ones x).ncard
    r + (ones x).ncard = q ∧
      (∑ i : Fractional x, x i.val) = (r : ℝ) ∧
      min r (Fintype.card (Fractional x) - r) ≤ 2 ∧
      ((IsEmpty (Fractional x) ∧ r = 0) ∨ (0 < r ∧ r < Fintype.card (Fractional x))) := by
  dsimp only
  let r := q - (ones x).ncard
  change r + (ones x).ncard = q ∧ _
  have hsplit := sum_eq_ones_add_fractional x hunit
  rw [htotal] at hsplit
  have hn : (ones x).ncard ≤ q := by
    have hn' : ((ones x).ncard : ℝ) ≤ (q : ℝ) := by
      have hnonneg : 0 ≤ ∑ i : Fractional x, x i.val :=
        Finset.sum_nonneg fun i _ => i.property.1.le
      linarith only [hsplit, hnonneg]
    exact_mod_cast hn'
  have hadd : r + (ones x).ncard = q := Nat.sub_add_cancel hn
  have hadd' : (r : ℝ) + ((ones x).ncard : ℝ) = (q : ℝ) := by exact_mod_cast hadd
  have hsum : (∑ i : Fractional x, x i.val) = (r : ℝ) := by
    linarith only [hsplit, hadd']
  refine ⟨hadd, hsum, ?_, ?_⟩
  · by_cases hr : r ≤ 2
    · exact (min_le_left _ _).trans hr
    · exact (min_le_right _ _).trans (by omega)
  · rcases isEmpty_or_nonempty (Fractional x) with he | hne
    · have hzero : (0 : ℝ) = (r : ℝ) := by
        simpa only [Finset.univ_eq_empty_iff.mpr he, Finset.sum_empty] using hsum
      exact Or.inl ⟨he, by exact_mod_cast hzero.symm⟩
    · have huniv : (Finset.univ : Finset (Fractional x)).Nonempty := Finset.univ_nonempty_iff.mpr hne
      have hl : (0 : ℝ) < ∑ i : Fractional x, x i.val := by
        simpa using Finset.sum_lt_sum_of_nonempty (f := fun _ : Fractional x => (0 : ℝ))
          (g := fun i : Fractional x => x i.val) huniv (fun i _ => i.property.1)
      have hu : (∑ i : Fractional x, x i.val) < (Fintype.card (Fractional x) : ℝ) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_lt_sum_of_nonempty (f := fun i : Fractional x => x i.val)
            (g := fun _ : Fractional x => (1 : ℝ)) huniv (fun i _ => i.property.2)
      rw [hsum] at hl hu
      exact Or.inr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

/-- Exact reduced rank, corank, and dimension bounds for real items plus the dummy. -/
theorem fractional_rank_bound [Fintype Item] (x : Option Item → ℝ)
    [Fintype (Fractional x)] (q : ℕ) (hunit : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (htotal : ∑ i, x i = (q : ℝ))
    (hreal : (@Finset.filter Item (fun i => 0 < x (some i) ∧ x (some i) < 1)
      (Classical.decPred _) Finset.univ).card ≤ 4) :
    let r := q - (ones x).ncard
    Fintype.card (Fractional x) ≤ 5 ∧
      r + (ones x).ncard = q ∧
      (∑ i : Fractional x, x i.val) = (r : ℝ) ∧
      min r (Fintype.card (Fractional x) - r) ≤ 2 ∧
      ((IsEmpty (Fractional x) ∧ r = 0) ∨ (0 < r ∧ r < Fintype.card (Fractional x))) := by
  have hcard := card_fractional_option_le_five x hreal
  exact ⟨hcard, fractional_rank_bound_of_card_le_five x q hunit htotal hcard⟩


end FairDivision.BF.Addendum.IdenticalFractionalRankBound
