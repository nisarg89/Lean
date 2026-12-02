import FairDivision.Finite.ProjectionRanking.WeightModel
import FairDivision.Finite.ProjectionRanking.TopHalves

/-! The normalized near-optimal rank weights depend continuously on the
projection data and exchange the two rows on reversing the direction. -/

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace FairDivision.Finite.ProjectionRanking.ContinuousWeights

open FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.WeightModel FairDivision.Finite.ProjectionRanking.TopHalves FairDivision.Topology.SimplexLayerProducts

theorem continuous_defect {X : Type*} [TopologicalSpace X] {m : ℕ} {S : Finset (Fin m)}
    {dir dummy : X → Plane} (hdir : Continuous dir) (hdummy : Continuous dummy) (A : Half S) :
    Continuous (fun x => rankDefect (scoreKey (S,dummy x) (dir x)) A) := by
  have score_continuous (k : Keys m) :
      Continuous (fun x => scoreKey (S,dummy x) (dir x) k) := by
    cases k with
    | none => exact (hdir.fst.mul hdummy.fst).add (hdir.snd.mul hdummy.snd)
    | some j =>
      change Continuous (fun x => (dir x).1 * (realPoint j).1 + (dir x).2 * (realPoint j).2)
      exact (hdir.fst.mul continuous_const).add (hdir.snd.mul continuous_const)
  unfold rankDefect
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact continuous_const.max ((score_continuous j).sub (score_continuous i))

private theorem weight_denom_pos {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (S : RankProfile m) (dir : Plane) :
    0 < ∑ A : Half S.1, max 0 (ε - rankDefect (scoreKey S dir) A) := by
  obtain ⟨A, opt⟩ := exists_rank_optimal S dir
  apply (Finset.sum_pos_iff_of_nonneg (fun _ _ => le_max_left 0 _)).mpr
  refine ⟨A, Finset.mem_univ _, ?_⟩
  rw [(rankDefect_eq_zero_iff _ _).mpr opt, sub_zero, max_eq_right hε.le]
  exact hε

theorem continuous_rank_weight {X : Type*} [TopologicalSpace X] {m : ℕ}
    (S : Finset (Fin m)) {dir dummy : X → Plane} (hdir : Continuous dir)
    (hdummy : Continuous dummy) {ε : ℝ} (hε : 0 < ε) (P : Binary m) :
    Continuous (fun x => rankWeight ε (S,dummy x) (dir x) P) := by
  classical
  have term (A : Half S) :
      Continuous (fun x => max 0 (ε - rankDefect (scoreKey (S,dummy x) (dir x)) A)) :=
    continuous_const.max (continuous_const.sub (continuous_defect hdir hdummy A))
  unfold rankWeight
  apply Continuous.div
  · refine continuous_finsetSum (Finset.univ : Finset (Half S)) (f := fun A x =>
      if projectedHalf A = P then max 0 (ε - rankDefect (scoreKey (S,dummy x) (dir x)) A) else 0) ?_
    intro A _
    by_cases eq : projectedHalf A = P
    · simpa only [ite_eq_left eq] using term A
    · simpa only [ite_eq_right eq] using (continuous_const : Continuous fun _ : X => (0 : ℝ))
  · exact continuous_finsetSum Finset.univ (fun A _ => term A)
  · exact fun x => (weight_denom_pos hε (S,dummy x) (dir x)).ne'

theorem rankWeight_pos_support {m : ℕ} (S : RankProfile m) (dir : Plane)
    {ε : ℝ} (hε : 0 < ε) {P : Binary m} (hP : 0 < rankWeight ε S dir P) :
    ∃ A : Half S.1, projectedHalf A = P ∧ rankDefect (scoreKey S dir) A < ε := by
  classical
  unfold rankWeight at hP
  have posSum := (div_pos_iff_of_pos_right (weight_denom_pos hε S dir)).mp hP
  have ⟨A, _, hA⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun A _ => by split <;> positivity)).mp posSum
  by_cases eq : projectedHalf A = P
  · rw [ite_eq_left eq, lt_max_iff, lt_self_iff_false, false_or, sub_pos] at hA
    exact ⟨A, eq, hA⟩
  · rw [ite_eq_right eq] at hA
    exact (lt_irrefl _ hA).elim

def rankDistribution {m : ℕ} (S : RankProfile m) (dir : Plane)
    (ε : ℝ) (hε : 0 < ε) : Weights (Binary m) := by
  classical
  refine ⟨rankWeight ε S dir, ?_, ?_⟩
  · intro P
    unfold rankWeight
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split <;> positivity))
      (weight_denom_pos hε S dir).le
  · simp only [rankWeight, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact div_self (weight_denom_pos hε S dir).ne'

theorem rankWeight_reverse {m : ℕ} (S : RankProfile m)
    (dir : Plane) (ε : ℝ) (P : Binary m) :
    rankWeight ε S (-dir.1,-dir.2) P = rankWeight ε S dir ((binaryPerm m).symm P) := by
  classical
  have scores : scoreKey S (-dir.1,-dir.2) = fun j => -scoreKey S dir j := by
    funext j
    unfold scoreKey projection
    ring
  have comp (A : Half S.1) :
      rankDefect (scoreKey S (-dir.1,-dir.2)) (complementEquiv S.1 A) =
          rankDefect (scoreKey S dir) A ∧
        projectedHalf (complementEquiv S.1 A) = binaryPerm m (projectedHalf A) := by
    obtain ⟨B, hB, defect, proj⟩ := complementHalf A
    have identity : B = complementEquiv S.1 A := Subtype.ext hB
    subst B
    exact ⟨scores.symm ▸ defect _, proj⟩
  unfold rankWeight
  congr 1
  · symm
    refine Fintype.sum_equiv (complementEquiv S.1) _ _ (fun A => ?_)
    rw [(comp A).1, (comp A).2]
    have eq : binaryPerm m (projectedHalf A) = P ↔ projectedHalf A = (binaryPerm m).symm P :=
      (Equiv.eq_symm_apply (binaryPerm m)).symm
    simp only [eq]
  · symm
    exact Fintype.sum_equiv (complementEquiv S.1) _ _ (fun A => by rw [(comp A).1])


end FairDivision.Finite.ProjectionRanking.ContinuousWeights
