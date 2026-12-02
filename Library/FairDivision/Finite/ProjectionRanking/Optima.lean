import FairDivision.Finite.ProjectionRanking.ProjectionOrder
import FairDivision.Finite.ProjectionRanking.TopHalves

/-! The optimal equal half choices of a fixed stock form a one-close clique. -/

set_option autoImplicit false

namespace FairDivision.Finite.ProjectionRanking.Optima

open FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.ProjectionOrder FairDivision.Finite.ProjectionRanking.TopHalves FairDivision.Finite.CyclicStockTransport

theorem key_tie_bound {m : ℕ} (S : RankProfile m) (dir : Plane)
    (hdir : dir ≠ (0,0)) (level : ℝ) :
    ((keys S.1).filter (fun k => scoreKey S dir k = level)).card ≤ 3 := by
  classical
  let K := (keys S.1).filter (fun k => scoreKey S dir k = level)
  have subset :
      K.eraseNone ⊆ Finset.univ.filter (fun j : Fin m => projection dir (realPoint j) = level) := by
    intro j hj
    have member := Finset.mem_eraseNone.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp member).2⟩
  have realCount := (Finset.card_le_card subset).trans (real_tie_card dir hdir level)
  change K.card ≤ 3
  by_cases mem : none ∈ K
  · rw [Finset.card_eraseNone_of_mem mem] at realCount
    omega
  · rw [Finset.card_eraseNone_of_notMem mem] at realCount
    omega

private theorem upper_difference {m : ℕ} (S : RankProfile m) (dir : Plane)
    (hdir : dir ≠ (0,0)) (A B : Half S.1)
    (hA : RankOptimal (scoreKey S dir) A) (hB : RankOptimal (scoreKey S dir) B) :
    (A.val \ B.val).card ≤ 1 := by
  classical
  by_contra! tooMany
  let left := A.val \ B.val
  let right := B.val \ A.val
  have commonSize : A.val.card = B.val.card := by
    have := A.property.2
    have := B.property.2
    omega
  have eqCard := Finset.card_sdiff_comm commonSize
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < left.card by exact (zero_lt_one.trans tooMany))
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < right.card by rw [← eqCard]; exact zero_lt_one.trans tooMany)
  have tie {i j : Keys m} (hi : i ∈ left) (hj : j ∈ right) :
      scoreKey S dir i = scoreKey S dir j := by
    obtain ⟨hiA, hiB⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hjB, hjA⟩ := Finset.mem_sdiff.mp hj
    exact le_antisymm (hB _ hjB _ (Finset.mem_sdiff.mpr ⟨A.property.1 hiA, hiB⟩))
      (hA _ hiA _ (Finset.mem_sdiff.mpr ⟨B.property.1 hjB, hjA⟩))
  have inc : left ∪ right ⊆ (keys S.1).filter (fun i => scoreKey S dir i = scoreKey S dir a) := by
    intro i hi
    rcases Finset.mem_union.mp hi with hg | hg
    · exact Finset.mem_filter.mpr ⟨A.property.1 (Finset.mem_sdiff.mp hg).1,
        (tie hg hb).trans (tie ha hb).symm⟩
    · exact Finset.mem_filter.mpr ⟨B.property.1 (Finset.mem_sdiff.mp hg).1, (tie ha hg).symm⟩
  have disjoint : Disjoint left right := Finset.disjoint_left.mpr (fun i hi hj =>
    (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mp hi).1)
  have total := (Finset.card_le_card inc).trans (key_tie_bound S dir hdir _)
  rw [Finset.card_union_of_disjoint disjoint] at total
  change (A.val \ B.val).card + (B.val \ A.val).card ≤ 3 at total
  omega

theorem rank_optima_oneClose {m : ℕ} (S : RankProfile m) (dir : Plane)
    (hdir : dir ≠ (0, 0)) : CloseFrames S S dir := by
  intro A B hA hB s
  have AB := upper_difference S dir hdir A B hA hB
  have BA := upper_difference S dir hdir B A hB hA
  have compl (P Q : Half S.1) : (keys S.1 \ P.val) \ (keys S.1 \ Q.val) = Q.val \ P.val := by
    ext i
    simp only [Finset.mem_sdiff]
    have useful : i ∈ Q.val → i ∈ keys S.1 := fun h => Q.property.1 h
    tauto
  fin_cases s
  · change (projectedHalf A 0 \ projectedHalf B 0).card ≤ 1 ∧
      (projectedHalf B 0 \ projectedHalf A 0).card ≤ 1
    rw [projected_zero, projected_zero]
    exact ⟨(card_real_sdiff_le _ _).trans AB, (card_real_sdiff_le _ _).trans BA⟩
  · change (projectedHalf A 1 \ projectedHalf B 1).card ≤ 1 ∧
      (projectedHalf B 1 \ projectedHalf A 1).card ≤ 1
    rw [projected_one, projected_one]
    refine ⟨(card_real_sdiff_le _ _).trans ?_, (card_real_sdiff_le _ _).trans ?_⟩
    · rwa [compl]
    · rwa [compl]


end FairDivision.Finite.ProjectionRanking.Optima
