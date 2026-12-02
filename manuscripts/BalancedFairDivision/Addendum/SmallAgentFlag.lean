import BalancedFairDivision.Addendum.Definitions
import FairDivision.Topology.NerveConnectivity.BarycentricInverseSimplex

/-! The allocation flag complex and its coordinate relabeling. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallAgentFlag

open FairDivision FairDivision.Topology.NerveConnectivity

/-- Both allocations differ by at most one item per position in either direction. -/
def OneClose {n m : ℕ} (A B : Allocation n m) : Prop :=
  ∀ s, (bundle A s \ bundle B s).card ≤ 1 ∧ (bundle B s \ bundle A s).card ≤ 1

/-- A balanced allocation using at most two intervals per position. -/
def Good {n m : ℕ} (A : Allocation n m) : Prop :=
  IsBalanced A ∧ IsIntervalConnected 2 A

/-- Nonempty cliques of good allocations. -/
def smallAllocationComplex (n m : ℕ) : PreAbstractSimplicialComplex (Allocation n m) where
  faces := {F | F.Nonempty ∧ (∀ A ∈ F, Good A) ∧ (∀ A ∈ F, ∀ B ∈ F, OneClose A B)}
  isRelLowerSet_faces := fun _ hF => ⟨hF.1, fun _ hsub hne =>
    ⟨hne, fun _ hA => hF.2.1 _ (hsub hA), fun _ hA _ hB => hF.2.2 _ (hsub hA) _ (hsub hB)⟩⟩

abbrev FlagPoint (n m : ℕ) := simplicialRealization (smallAllocationComplex n m)

/-- Positions are relabeled after the allocation assigns each item. -/
abbrev relabelAllocation {n m : ℕ} (perm : Equiv.Perm (Fin n)) :
    Equiv.Perm (Allocation n m) where
  toFun A item := perm (A item)
  invFun A item := perm.symm (A item)
  left_inv A := funext fun item => perm.symm_apply_apply (A item)
  right_inv A := funext fun item => perm.apply_symm_apply (A item)

set_option linter.deprecated false in
/-- Push the weights forward by the allocation permutation. -/
noncomputable def relabelWeights {n m : ℕ} (perm : Equiv.Perm (Fin n))
    (w : stdSimplex ℝ (Allocation n m)) : stdSimplex ℝ (Allocation n m) :=
  ⟨fun A => w.1 ((relabelAllocation perm).symm A),
    fun A => w.2.1 ((relabelAllocation perm).symm A),
    ((relabelAllocation (m := m) perm).symm.sum_comp w.1).trans w.2.2⟩

end FairDivision.BF.Addendum.SmallAgentFlag
