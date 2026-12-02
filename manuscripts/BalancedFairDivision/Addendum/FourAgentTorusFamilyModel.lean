import BalancedFairDivision.Addendum.FourAgentObstructionModel
import BalancedFairDivision.Addendum.FourAgentRankWeightModel

/-! Combining two complementary binary stocks into a complete four-position allocation. -/

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace FairDivision.BF.Addendum.FourAgentTorusFamilyModel

open FairDivision FourAgentRankModel FourAgentTorusAssembly FourAgentObstructionModel

def combinedAllocation {m : ℕ} (P Q : Binary m) : Allocation 4 m :=
  fun j => if j ∈ P 0 then 0 else if j ∈ P 1 then 1 else if j ∈ Q 0 then 2 else 3

def BalancedParents {m : ℕ} (S T : Finset (Fin m)) : Prop :=
  Disjoint S T ∧ S ∪ T = Finset.univ ∧ m / 2 ≤ S.card ∧
    S.card ≤ upperSize 2 m ∧ m / 2 ≤ T.card ∧ T.card ≤ upperSize 2 m

def ChildEquivariant {m : ℕ} {Z : Type*} [TopologicalSpace Z]
    (f : C(FourAgentRankModel.Circle × FourAgentRankModel.Circle × Z, AllocationFlagRealization m)) : Prop :=
  (∀ u v t, (f (halfTurn u,v,t)).val = relabelWeights (relabelAllocation leftPermutation)
    (f (u,v,t)).val) ∧
  (∀ u v t, (f (u,halfTurn v,t)).val = relabelWeights (relabelAllocation rightPermutation)
    (f (u,v,t)).val)

noncomputable def combinedWeight {m : ℕ} (L R : Weights (Binary m)) (A : Allocation 4 m) : ℝ := by
  classical
  exact ∑ P : Binary m, ∑ Q : Binary m,
    if combinedAllocation P Q = A then L.val P * R.val Q else 0

end FairDivision.BF.Addendum.FourAgentTorusFamilyModel
