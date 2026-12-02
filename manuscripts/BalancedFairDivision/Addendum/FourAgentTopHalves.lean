import BalancedFairDivision.Addendum.FourAgentRankModel
import Mathlib.Data.Finset.Option

/-! Finite ranking, complementary half sizes, and the score defect. -/

set_option autoImplicit false
open scoped BigOperators

namespace FairDivision.BF.Addendum.FourAgentTopHalves

open FairDivision FourAgentRankModel FourAgentStockTransport

@[simp] theorem some_mem_keys {m : ℕ} {S : Finset (Fin m)} {j : Fin m} :
    some j ∈ keys S ↔ j ∈ S := by
  classical
  by_cases even : S.card % 2 = 0 <;>
    simp [keys, even, realEmbedding]

@[simp] theorem none_mem_keys {m : ℕ} {S : Finset (Fin m)} :
    none ∈ keys S ↔ S.card % 2 ≠ 0 := by
  classical
  by_cases even : S.card % 2 = 0 <;>
    simp [keys, even, realEmbedding]

theorem card_keys {m : ℕ} (S : Finset (Fin m)) :
    (keys S).card = S.card + S.card % 2 := by
  classical
  by_cases even : S.card % 2 = 0
  · simp [keys, even]
  · have notMem : none ∉ S.map (realEmbedding m) := by simp [realEmbedding]
    have odd : S.card % 2 = 1 := by omega
    rw [keys, ite_eq_right even, Finset.card_insert_of_notMem notMem, Finset.card_map, odd]

theorem projected_zero {m : ℕ} {S : Finset (Fin m)} (A : Half S) :
    projectedHalf A 0 = A.val.eraseNone := by
  ext j
  simp only [projectedHalf, Finset.mem_filter, Finset.mem_eraseNone]
  exact ⟨And.right, fun h => ⟨some_mem_keys.mp (A.property.1 h), h⟩⟩

theorem projected_one {m : ℕ} {S : Finset (Fin m)} (A : Half S) :
    projectedHalf A 1 = (keys S \ A.val).eraseNone := by
  ext j
  simp [projectedHalf]

theorem projected_partition {m : ℕ} {S : Finset (Fin m)} (A : Half S) :
    Disjoint (projectedHalf A 0) (projectedHalf A 1) ∧
    projectedHalf A 0 ∪ projectedHalf A 1 = S := by
  constructor
  · rw [Finset.disjoint_left]
    intro j hj₀ hj₁
    rw [projected_zero, Finset.mem_eraseNone] at hj₀
    rw [projected_one, Finset.mem_eraseNone, Finset.mem_sdiff] at hj₁
    exact hj₁.2 hj₀
  · ext j
    rw [projected_zero, projected_one, Finset.mem_union, Finset.mem_eraseNone,
      Finset.mem_eraseNone, Finset.mem_sdiff, some_mem_keys]
    exact ⟨fun h => h.elim (fun hj => some_mem_keys.mp (A.property.1 hj)) And.left,
      fun hj => or_iff_not_imp_left.mpr (fun h => ⟨hj, h⟩)⟩

theorem projected_balanced {m : ℕ} {S : Finset (Fin m)} (A : Half S) (s : Fin 2) :
    (projectedHalf A s).card = S.card / 2 ∨ (projectedHalf A s).card = upperSize 2 S.card := by
  have hc := A.property.2
  have hsd := Finset.card_sdiff_add_card_eq_card A.property.1
  have keysSize := card_keys S
  have balance {B : Finset (Keys m)} (hB : B ⊆ keys S) (hsize : 2 * B.card = (keys S).card) :
      B.eraseNone.card = S.card / 2 ∨ B.eraseNone.card = upperSize 2 S.card := by
    unfold upperSize
    by_cases mem : none ∈ B
    · have odd : S.card % 2 ≠ 0 := none_mem_keys.mp (hB mem)
      rw [Finset.card_eraseNone_of_mem mem, ite_eq_right odd]
      left
      omega
    · rw [Finset.card_eraseNone_of_notMem mem]
      split <;> omega
  fin_cases s
  · change (projectedHalf A 0).card = S.card / 2 ∨ (projectedHalf A 0).card = upperSize 2 S.card
    rw [projected_zero]
    exact balance A.property.1 hc
  · change (projectedHalf A 1).card = S.card / 2 ∨ (projectedHalf A 1).card = upperSize 2 S.card
    rw [projected_one]
    exact balance Finset.sdiff_subset (by omega)

theorem exists_rank_optimal {m : ℕ} (S : RankProfile m) (dir : Plane) :
    ∃ A : Half S.1, RankOptimal (scoreKey S dir) A := by
  classical
  let stock := keys S.1
  have size := card_keys S.1
  obtain ⟨subset, hsubset, halfCard⟩ :=
    Finset.exists_subset_card_eq (s := stock) (n := stock.card / 2) (Nat.div_le_self _ _)
  have exactHalf : 2 * subset.card = stock.card := by
    change stock.card = S.1.card + S.1.card % 2 at size
    omega
  let baseChoice : Half S.1 := ⟨subset, hsubset, exactHalf⟩
  let weight (A : Half S.1) := ∑ j ∈ A.val, scoreKey S dir j
  obtain ⟨A, _, maximum⟩ :=
    Finset.exists_max_image Finset.univ weight ⟨baseChoice, Finset.mem_univ _⟩
  refine ⟨A, ?_⟩
  intro i hi j hj
  obtain ⟨js, jnot⟩ := Finset.mem_sdiff.mp hj
  let changed := insert j (A.val.erase i)
  have jnotErase : j ∉ A.val.erase i := fun h => jnot (Finset.mem_of_mem_erase h)
  have changedSub : changed ⊆ stock := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact js
    · exact A.property.1 (Finset.mem_of_mem_erase hk)
  have changedCard : changed.card = A.val.card := by
    have nonempty := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Finset.card_insert_of_notMem jnotErase, Finset.card_erase_of_mem hi]
    omega
  let alternative : Half S.1 := ⟨changed, changedSub, by rw [changedCard]; exact A.property.2⟩
  have maxScore := maximum alternative (Finset.mem_univ alternative)
  change (∑ k ∈ changed, scoreKey S dir k) ≤ ∑ k ∈ A.val, scoreKey S dir k at maxScore
  rw [Finset.sum_insert jnotErase, ← Finset.sum_erase_add _ _ hi] at maxScore
  linarith

theorem rankDefect_nonneg {m : ℕ} {S : Finset (Fin m)}
    (score : Keys m → ℝ) (A : Half S) : 0 ≤ rankDefect score A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem rankDefect_eq_zero_iff {m : ℕ} {S : Finset (Fin m)}
    (score : Keys m → ℝ) (A : Half S) :
    rankDefect score A = 0 ↔ RankOptimal score A := by
  unfold rankDefect
  constructor
  · intro h i hi j hj
    have sumZero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left 0 _)).mp h i hi
    have valueZero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_left 0 _)).mp sumZero j hj
    exact sub_nonpos.mp ((le_max_right 0 _).trans_eq valueZero)
  · intro optimum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    exact max_eq_left (sub_nonpos.mpr (optimum i hi j hj))

def complementEquiv {m : ℕ} (S : Finset (Fin m)) : Equiv.Perm (Half S) where
  toFun A := ⟨keys S \ A.val, Finset.sdiff_subset, by
    have := Finset.card_sdiff_add_card_eq_card A.property.1
    have := A.property.2
    omega⟩
  invFun A := ⟨keys S \ A.val, Finset.sdiff_subset, by
    have := Finset.card_sdiff_add_card_eq_card A.property.1
    have := A.property.2
    omega⟩
  left_inv A := Subtype.ext (Finset.sdiff_sdiff_eq_self A.property.1)
  right_inv A := Subtype.ext (Finset.sdiff_sdiff_eq_self A.property.1)

theorem complementHalf {m : ℕ} {S : Finset (Fin m)} (A : Half S) :
    ∃ B : Half S, B.val = keys S \ A.val ∧
      (∀ score : Keys m → ℝ, rankDefect (fun j => -score j) B = rankDefect score A) ∧
      projectedHalf B = Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl _) (projectedHalf A) := by
  let B := complementEquiv S A
  have compl : B.val = keys S \ A.val := rfl
  have complCompl : keys S \ B.val = A.val := Finset.sdiff_sdiff_eq_self A.property.1
  refine ⟨B, compl, ?_, ?_⟩
  · intro score
    rw [rankDefect, rankDefect, complCompl, compl, Finset.sum_comm]
    simp only [neg_sub_neg]
  · funext s
    fin_cases s
    · change projectedHalf B 0 = projectedHalf A 1
      rw [projected_zero, projected_one, compl]
    · change projectedHalf B 1 = projectedHalf A 0
      rw [projected_one, projected_zero, complCompl]

theorem rankCuts_nested_or_tie {I : Type*} [DecidableEq I] {S A B : Finset I}
    (score : I → ℝ) (hA : RankCut S score A) (hB : RankCut S score B)
    (hlevels : ∀ t : ℝ, (S.filter (fun i => score i = t)).card ≤ 2) :
    A ⊆ B ∨ B ⊆ A ∨ ∃ a b, A \ B = {a} ∧ B \ A = {b} ∧ score a = score b := by
  by_cases ab : A ⊆ B
  · exact Or.inl ab
  by_cases ba : B ⊆ A
  · exact Or.inr (Or.inl ba)
  obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.mpr ab
  obtain ⟨b, hb⟩ := Finset.sdiff_nonempty.mpr ba
  have same {x y : I} (hx : x ∈ A \ B) (hy : y ∈ B \ A) : score x = score y := by
    obtain ⟨xa, xb⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨yb, ya⟩ := Finset.mem_sdiff.mp hy
    exact le_antisymm (hB.2 y yb x (Finset.mem_sdiff.mpr ⟨hA.1 xa, xb⟩))
      (hA.2 x xa y (Finset.mem_sdiff.mpr ⟨hB.1 yb, ya⟩))
  have subset : (A \ B) ∪ (B \ A) ⊆ S.filter (fun i => score i = score a) := by
    intro x hx
    rw [Finset.mem_filter]
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ⟨hA.1 (Finset.mem_sdiff.mp hx).1, (same hx hb).trans (same ha hb).symm⟩
    · exact ⟨hB.1 (Finset.mem_sdiff.mp hx).1, (same ha hx).symm⟩
  have disjoint : Disjoint (A \ B) (B \ A) := by
    refine Finset.disjoint_left.mpr (fun x xa xb => ?_)
    exact (Finset.mem_sdiff.mp xb).2 (Finset.mem_sdiff.mp xa).1
  have unionCard := (Finset.card_le_card subset).trans (hlevels (score a))
  rw [Finset.card_union_of_disjoint disjoint] at unionCard
  have positiveA := Finset.card_pos.mpr ⟨a, ha⟩
  have positiveB := Finset.card_pos.mpr ⟨b, hb⟩
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show (A \ B).card = 1 by omega)
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show (B \ A).card = 1 by omega)
  exact Or.inr (Or.inr ⟨u, v, hu, hv,
    same (hu.symm ▸ Finset.mem_singleton_self u) (hv.symm ▸ Finset.mem_singleton_self v)⟩)

theorem card_real_sdiff_le {m : ℕ} (S T : Finset (Keys m)) :
    (S.eraseNone \ T.eraseNone).card ≤ (S \ T).card := by
  classical
  have eqSets : S.eraseNone \ T.eraseNone = (S \ T).eraseNone := by
    ext i
    simp
  rw [eqSets]
  exact Finset.card_eraseNone_le _


end FairDivision.BF.Addendum.FourAgentTopHalves
