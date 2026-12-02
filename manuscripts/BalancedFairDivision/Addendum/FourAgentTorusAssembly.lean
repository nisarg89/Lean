import FairDivision.Topology.SimplexLayerProducts
import FairDivision.Topology.ThreeTorusObstruction.Action
import BalancedFairDivision.Addendum.Definitions
import Mathlib.Topology.Covering.AddCircle

/-!
# Four-agent torus-map target

The target is a continuous map from two child circles and a period-two parent
circle into the geometric realization of the flag complex of complete balanced,
two-interval allocations. Translation by half a parent period must swap the child
coordinates and relabel the two parent groups.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.FourAgentTorusAssembly

open FairDivision.Topology.ThreeTorusObstruction

open FairDivision
open scoped BigOperators

export FairDivision.Topology.SimplexLayerProducts
  (Weights productWeights productWeightsMap parentSwapIndex layerSwapIndex relabelWeights
   productWeights_childSwap layerWeights layerWeights_masses layerWeights_parent_boundary
   productCylinderMap productCylinderMap_parent_boundary)

/-- One-close adjacency of complete four-agent allocations, position by position. -/
def OneCloseAllocation {m : ℕ} (left right : Allocation 4 m) : Prop :=
  ∀ agent, (bundle left agent \ bundle right agent).card ≤ 1 ∧
    (bundle right agent \ bundle left agent).card ≤ 1

def GoodFourAllocation {m : ℕ} (allocation : Allocation 4 m) : Prop :=
  IsBalanced allocation ∧ IsIntervalConnected 2 allocation

private def parentChildAgent (parent child : Fin 2) : Fin 4 :=
  ⟨2 * parent.val + child.val, by
    have parentBound := parent.isLt
    have childBound := child.isLt
    omega⟩

private def parentOfFourAgent (agent : Fin 4) : Fin 2 :=
  ⟨agent.val / 2, by
    have agentBound := agent.isLt
    omega⟩

private def childOfFourAgent (agent : Fin 4) : Fin 2 :=
  ⟨agent.val % 2, Nat.mod_lt _ (by decide)⟩

private theorem parentChildAgent_decode (agent : Fin 4) :
    parentChildAgent (parentOfFourAgent agent) (childOfFourAgent agent) = agent := by
  apply Fin.ext
  have agentBound := agent.isLt
  change 2 * (agent.val / 2) + agent.val % 2 = agent.val
  omega

private theorem parentChildAgent_eq_iff (parent child : Fin 2) (agent : Fin 4) :
    parentChildAgent parent child = agent ↔
      parent = parentOfFourAgent agent ∧ child = childOfFourAgent agent := by
  constructor
  · intro h
    have hvalue := congrArg Fin.val h
    have parentBound := parent.isLt
    have childBound := child.isLt
    have agentBound := agent.isLt
    change 2 * parent.val + child.val = agent.val at hvalue
    constructor
    · apply Fin.ext
      change parent.val = agent.val / 2
      omega
    · apply Fin.ext
      change child.val = agent.val % 2
      omega
  · rintro ⟨rfl, rfl⟩
    exact parentChildAgent_decode agent

/-- Assign every item to a parent group and then to one of that group's two
children. The result is a complete allocation, not a pair of partial bundles. -/
abbrev assembleFourAgentAllocation {m : ℕ} (parent : Fin m → Fin 2)
    (child : Fin 2 → Allocation 2 m) : Allocation 4 m :=
  fun item => parentChildAgent (parent item) (child (parent item) item)

/-- Each actual four-agent bundle is its parent's local bundle intersected
with that parent's stock. -/
theorem bundle_assembleFourAgentAllocation {m : ℕ} (parent : Fin m → Fin 2)
    (child : Fin 2 → Allocation 2 m) (agent : Fin 4) :
    bundle (assembleFourAgentAllocation parent child) agent =
      bundle (child (parentOfFourAgent agent)) (childOfFourAgent agent) ∩
        Finset.univ.filter (fun item => parent item = parentOfFourAgent agent) := by
  ext item
  simp only [bundle, assembleFourAgentAllocation, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_inter]
  rw [parentChildAgent_eq_iff]
  constructor
  · rintro ⟨parentLabel, childLabel⟩
    exact ⟨by simpa only [parentLabel] using childLabel, parentLabel⟩
  · rintro ⟨childLabel, parentLabel⟩
    exact ⟨parentLabel, by simpa only [parentLabel] using childLabel⟩

/-- Agent relabeling as a permutation of complete allocations. -/
abbrev relabelAllocation {m : ℕ} (agentPerm : Equiv.Perm (Fin 4)) :
    Equiv.Perm (Allocation 4 m) where
  toFun allocation := fun item => agentPerm (allocation item)
  invFun allocation := fun item => agentPerm.symm (allocation item)
  left_inv := by
    intro allocation
    funext item
    simp
  right_inv := by
    intro allocation
    funext item
    simp

@[simp] theorem bundle_relabelAllocation {m : ℕ} (agentPerm : Equiv.Perm (Fin 4))
    (allocation : Allocation 4 m) (agent : Fin 4) :
    bundle (relabelAllocation agentPerm allocation) agent =
      bundle allocation (agentPerm.symm agent) := by
  ext item
  simp only [FairDivision.bundle, relabelAllocation, Finset.mem_filter,
    Finset.mem_univ, true_and]
  change agentPerm (allocation item) = agent ↔
    allocation item = agentPerm.symm agent
  constructor
  · intro hOwner
    simpa using congrArg agentPerm.symm hOwner
  · intro hLabel
    rw [hLabel, agentPerm.apply_symm_apply]

theorem GoodFourAllocation_relabel_iff {m : ℕ} (agentPerm : Equiv.Perm (Fin 4))
    (allocation : Allocation 4 m) :
    GoodFourAllocation (relabelAllocation agentPerm allocation) ↔
      GoodFourAllocation allocation := by
  constructor
  · rintro ⟨balanced, intervals⟩
    constructor
    · intro agent
      simpa only [bundle_relabelAllocation, Equiv.symm_apply_apply] using
        balanced (agentPerm agent)
    · intro agent
      simpa only [bundle_relabelAllocation, Equiv.symm_apply_apply] using
        intervals (agentPerm agent)
  · rintro ⟨balanced, intervals⟩
    constructor
    · intro agent
      simpa only [bundle_relabelAllocation] using balanced (agentPerm.symm agent)
    · intro agent
      simpa only [bundle_relabelAllocation] using intervals (agentPerm.symm agent)

/-- The finite geometric realization of the flag complex on complete good
allocations: every positively weighted vertex is balanced and two-interval,
and the positive support is a clique under one-close adjacency. -/
def AllocationFlagRealization (m : ℕ) :=
  {weights : Weights (Allocation 4 m) //
    (∀ allocation, 0 < weights.1 allocation → GoodFourAllocation allocation) ∧
    (∀ left right, 0 < weights.1 left → 0 < weights.1 right →
      OneCloseAllocation left right)}

instance allocationFlagRealizationTopologicalSpace {m : ℕ} :
    TopologicalSpace (AllocationFlagRealization m) := by
  unfold AllocationFlagRealization
  infer_instance

/-- Exact torus-map goal for a parent-group involution on allocations. The
involution is intended to be the agent relabeling exchanging the two parent
groups. The contract includes preservation of good vertices and one-close
edges. It states the missing map, not its construction. -/
def HasParentSwapEquivariantTorusMap {m : ℕ}
    (parentSwap : Equiv.Perm (Allocation 4 m)) : Prop :=
  parentSwap * parentSwap = 1 ∧
    (∀ allocation, GoodFourAllocation allocation ↔
      GoodFourAllocation (parentSwap allocation)) ∧
    (∀ left right, OneCloseAllocation left right ↔
      OneCloseAllocation (parentSwap left) (parentSwap right)) ∧
    ∃ map : C(ThreeTorus, AllocationFlagRealization m),
      ∀ left right parent,
        (map (right, (left, parent + ((1 : ℝ) : AddCircle (2 : ℝ))))).1 =
          relabelWeights parentSwap (map (left, (right, parent))).1

theorem OneCloseAllocation.symm {m : ℕ} {left right : Allocation 4 m}
    (h : OneCloseAllocation left right) : OneCloseAllocation right left := by
  intro agent
  exact ⟨(h agent).2, (h agent).1⟩

private theorem oldWeight_pos_of_layer {V : Type*} [Fintype V]
    (t : unitInterval) (old new : Weights V) (v : V)
    (h : 0 < (layerWeights t old new).1 (.inl v)) : 0 < old.1 v := by
  have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hv : 0 ≤ old.1 v := old.2.1 v
  change 0 < (1 - (t : ℝ)) * old.1 v at h
  by_contra hn
  have hn' : old.1 v ≤ 0 := le_of_not_gt hn
  have hle := mul_nonpos_of_nonneg_of_nonpos ht hn'
  linarith

private theorem newWeight_pos_of_layer {V : Type*} [Fintype V]
    (t : unitInterval) (old new : Weights V) (v : V)
    (h : 0 < (layerWeights t old new).1 (.inr v)) : 0 < new.1 v := by
  have ht : 0 ≤ (t : ℝ) := t.2.1
  have hv : 0 ≤ new.1 v := new.2.1 v
  change 0 < (t : ℝ) * new.1 v at h
  by_contra hn
  have hn' : new.1 v ≤ 0 := le_of_not_gt hn
  have hle := mul_nonpos_of_nonneg_of_nonpos ht hn'
  linarith

/-- Every supported vertex has balanced bundles and at most two intervals when
the stock carrier satisfies those properties. -/
theorem layer_support_good {m : ℕ} {V : Type*} [Fintype V]
    (assemble : Sum V V → Allocation 4 m)
    (good : ∀ vertex, GoodFourAllocation (assemble vertex))
    (t : unitInterval) (old new : Weights V) :
    ∀ vertex, 0 < (layerWeights t old new).1 vertex →
      GoodFourAllocation (assemble vertex) := by
  intro vertex _
  exact good vertex

/-- Product-layer support is a clique whenever each child-loop support and
the cross-stock support satisfy one-closeness. -/
theorem layer_support_oneClose {m : ℕ} {V : Type*} [Fintype V]
    (assemble : Sum V V → Allocation 4 m) (t : unitInterval)
    (old new : Weights V)
    (oldClose : ∀ a b, 0 < old.1 a → 0 < old.1 b →
      OneCloseAllocation (assemble (.inl a)) (assemble (.inl b)))
    (newClose : ∀ a b, 0 < new.1 a → 0 < new.1 b →
      OneCloseAllocation (assemble (.inr a)) (assemble (.inr b)))
    (crossClose : ∀ a b, 0 < old.1 a → 0 < new.1 b →
      OneCloseAllocation (assemble (.inl a)) (assemble (.inr b))) :
    ∀ left right,
      0 < (layerWeights t old new).1 left →
      0 < (layerWeights t old new).1 right →
      OneCloseAllocation (assemble left) (assemble right) := by
  intro left right hleft hright
  cases left with
  | inl a =>
      have ha := oldWeight_pos_of_layer t old new a hleft
      cases right with
      | inl b => exact oldClose a b ha (oldWeight_pos_of_layer t old new b hright)
      | inr b => exact crossClose a b ha (newWeight_pos_of_layer t old new b hright)
  | inr a =>
      have ha := newWeight_pos_of_layer t old new a hleft
      cases right with
      | inl b => exact (crossClose b a (oldWeight_pos_of_layer t old new b hright) ha).symm
      | inr b => exact newClose a b ha (newWeight_pos_of_layer t old new b hright)

/-- For `m > 8`, both complementary parent stocks have at least four items. -/
theorem parent_stock_sizes_ge_four {m : ℕ} (hm : 8 < m) :
    4 ≤ m / 2 ∧ 4 ≤ upperSize 2 m := by
  unfold upperSize
  omega


end FairDivision.BF.Addendum.FourAgentTorusAssembly
