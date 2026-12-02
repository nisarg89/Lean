import BalancedFairDivision.Addendum.FourAgentCylinderConcat
import FairDivision.Finite.ProjectionRanking.StockSchedule

/-! Rank profiles prescribe the exact boundaries of the parent cylinders. -/

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace FairDivision.BF.Addendum.FourAgentRankCylinder

open FairDivision FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.WeightModel FourAgentTorusAssembly
open FourAgentTorusFamilyModel FourAgentCylinderConcat FairDivision.Finite.ProjectionRanking.StockSchedule

abbrev FramePair (m : ℕ) := RankProfile m × RankProfile m

def windowFrames (m i : ℕ) : FramePair m := (intervalProfile m i, complementProfile m i)

def profileWeight {m : ℕ} (ε : ℝ) (P : FramePair m)
    (u v : FairDivision.Finite.ProjectionRanking.Model.Circle) (A : Allocation 4 m) : ℝ := by
  classical
  exact ∑ L : Binary m, ∑ R : Binary m, if combinedAllocation L R = A then
    rankWeight ε P.1 (direction u) L * rankWeight ε P.2 (direction v) R else 0

def RankCylinder {m : ℕ} (ε : ℝ) (P Q : FramePair m) : Prop :=
  ∃ H : C(ParentCylinder, AllocationFlagRealization m), ChildEquivariant H ∧
    (∀ u v A, (H (u,v,startTime)).val.val A = profileWeight ε P u v A) ∧
    (∀ u v A, (H (u,v,endTime)).val.val A = profileWeight ε Q u v A)

theorem RankCylinder.trans {m : ℕ} {ε : ℝ} {P Q R : FramePair m}
    (h : RankCylinder ε P Q) (g : RankCylinder ε Q R) : RankCylinder ε P R := by
  obtain ⟨F,hF,startF,endF⟩ := h
  obtain ⟨G,hG,startG,endG⟩ := g
  have agree (u v : FairDivision.Finite.ProjectionRanking.Model.Circle) : F (u,v,endTime) = G (u,v,startTime) := by
    apply Subtype.ext
    apply Subtype.ext
    funext A
    exact (endF u v A).trans (startG u v A).symm
  obtain ⟨H,hH,startH,endH⟩ := append_parent_cylinders F G hF hG agree
  exact ⟨H,hH,fun u v A => by rw [startH, startF],fun u v A => by rw [endH, endG]⟩

def ForSmallPositive (P : ℝ → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → P ε

theorem ForSmallPositive.and {P Q : ℝ → Prop} (p : ForSmallPositive P) (q : ForSmallPositive Q) :
    ForSmallPositive (fun ε => P ε ∧ Q ε) := by
  obtain ⟨d,hd,hp⟩ := p
  obtain ⟨e,he,hq⟩ := q
  exact ⟨min d e,lt_min hd he,fun ε ep h => ⟨hp ε ep (h.trans (min_le_left _ _)),
    hq ε ep (h.trans (min_le_right _ _))⟩⟩

theorem ForSmallPositive.imp {P Q : ℝ → Prop} (p : ForSmallPositive P)
    (h : ∀ ε, 0 < ε → P ε → Q ε) : ForSmallPositive Q := by
  obtain ⟨d,hd,hp⟩ := p
  exact ⟨d,hd,fun ε ep small => h ε ep (hp ε ep small)⟩

theorem walk_window {m : ℕ}
    (base : ForSmallPositive (fun ε => RankCylinder ε (windowFrames m 0) (windowFrames m 0)))
    (step : ∀ i, i < m / 2 → ForSmallPositive
      (fun ε => RankCylinder ε (windowFrames m i) (windowFrames m (i + 1))))
    (i : ℕ) (ih : i ≤ m / 2) :
    ForSmallPositive (fun ε => RankCylinder ε (windowFrames m 0) (windowFrames m i)) := by
  induction i with
  | zero => exact base
  | succ i prev =>
    have stepBound : i < m / 2 := by omega
    exact ((prev stepBound.le).and (step i stepBound)).imp (fun _ _ h => h.1.trans h.2)

theorem window_balancedParents {m i : ℕ} (hi : i ≤ m / 2) :
    BalancedParents (movingStock m i) (otherStock m i) := by
  obtain ⟨count,other,_,_⟩ := stock_schedule hi
  have ceil : upperSize 2 m = m - m / 2 := by
    unfold upperSize
    split <;> omega
  refine ⟨?_,Finset.union_sdiff_of_subset (Finset.subset_univ _),?_,?_,?_,?_⟩
  · rw [Finset.disjoint_left]
    exact fun _ inStock inOther => (Finset.mem_sdiff.mp inOther).2 inStock
  all_goals omega

theorem profileWeight_from_distributions {m : ℕ} (ε : ℝ) (P : FramePair m)
    (u v : FairDivision.Finite.ProjectionRanking.Model.Circle) (L R : Weights (Binary m))
    (first : ∀ p, L.val p = rankWeight ε P.1 (direction u) p)
    (second : ∀ p, R.val p = rankWeight ε P.2 (direction v) p)
    (A : Allocation 4 m) :
    combinedWeight L R A = profileWeight ε P u v A := by
  classical
  unfold combinedWeight profileWeight
  simp only [first, second]


end FairDivision.BF.Addendum.FourAgentRankCylinder
