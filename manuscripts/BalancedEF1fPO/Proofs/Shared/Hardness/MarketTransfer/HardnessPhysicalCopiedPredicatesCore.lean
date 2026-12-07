import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopiedBundle
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopiedScalingSwap
import Mathlib.Tactic

/-!
# Physical-item output predicates for replicated FE instances

The public copied market gives a value for each *labeled physical item*.
Earlier replication lemmas use a square type-value table because every
copy of a type has the same value. Here the physical predicates make
that correspondence explicit. They state Pareto optimality and the two
fairness notions directly for the rectangular public table, then
transport them to the square-table lemmas.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Value to agent `i` of the physical copied bundle owned by `j`. -/
def physicalCopiedValue {A Q : ℕ}
    (v : Fin A → Fin (A * Q) → ℝ)
    (B : ReplicatedAssignment A Q)
    (i j : Fin A) : ℝ :=
  ∑ gc ∈ copiedBundle B j, v i (finProdFinEquiv gc)

/-- Physical-item values agree with a square table of type values. -/
def IsTypeConstantCopiedTable {A Q : ℕ}
    (v : Fin A → Fin (A * Q) → ℝ)
    (w : Fin A → Fin A → ℝ) : Prop :=
  ∀ i : Fin A, ∀ gc : Fin A × Fin Q,
    v i (finProdFinEquiv gc) = w i gc.1

/-- Under type-constant values, the physical and type-count formulas
for every copied bundle coincide exactly. -/
theorem physicalCopiedValue_eq_replicatedValue
    {A Q : ℕ}
    (v : Fin A → Fin (A * Q) → ℝ)
    (w : Fin A → Fin A → ℝ)
    (hv : IsTypeConstantCopiedTable v w)
    (B : ReplicatedAssignment A Q)
    (i j : Fin A) :
    physicalCopiedValue v B i j = replicatedValue w B i j := by
  rw [replicatedValue_eq_copiedBundle_sum]
  unfold physicalCopiedValue
  apply Finset.sum_congr rfl
  intro gc _
  exact hv i gc

/-- Exact-quota Pareto optimality for the physical public market. -/
def IsPhysicalCopiedPO {A Q : ℕ}
    (v : Fin A → Fin (A * Q) → ℝ)
    (B : ReplicatedAssignment A Q) : Prop :=
  IsExactCopyQuota B ∧
  ∀ C : ReplicatedAssignment A Q, IsExactCopyQuota C →
    ¬ ((∀ i : Fin A,
      physicalCopiedValue v B i i ≤ physicalCopiedValue v C i i) ∧
      ∃ i : Fin A,
        physicalCopiedValue v B i i < physicalCopiedValue v C i i)

/-- Goods EF1 on the actual labeled-item valuation table. -/
def IsPhysicalCopiedGoodsEF1 {A Q : ℕ} (ε : ℝ)
    (v : Fin A → Fin (A * Q) → ℝ)
    (B : ReplicatedAssignment A Q) : Prop :=
  ∀ i j : Fin A,
    physicalCopiedValue v B i j ≤
        (1 + ε) * physicalCopiedValue v B i i ∨
    ∃ gc : Fin A × Fin Q, B gc = j ∧
      physicalCopiedValue v B i j - v i (finProdFinEquiv gc) ≤
        (1 + ε) * physicalCopiedValue v B i i

/-- Chores EF1 on physical nonnegative item costs. -/
def IsPhysicalCopiedChoresEF1 {A Q : ℕ} (ε : ℝ)
    (c : Fin A → Fin (A * Q) → ℝ)
    (B : ReplicatedAssignment A Q) : Prop :=
  ∀ i j : Fin A,
    physicalCopiedValue c B i i ≤ physicalCopiedValue c B i j ∨
    ∃ gc : Fin A × Fin Q, B gc = i ∧
      physicalCopiedValue c B i i - c i (finProdFinEquiv gc) ≤
        (1 + ε) * physicalCopiedValue c B i j

/-- Goods swap-EF on physical labeled item values. -/
def IsPhysicalCopiedGoodsSwap {A Q : ℕ} (ε : ℝ)
    (v : Fin A → Fin (A * Q) → ℝ)
    (B : ReplicatedAssignment A Q) : Prop :=
  ∀ i j : Fin A,
    physicalCopiedValue v B i j ≤ physicalCopiedValue v B i i ∨
    ∃ h g : Fin A × Fin Q,
      B h = i ∧ B g = j ∧
      physicalCopiedValue v B i j -
          (v i (finProdFinEquiv g) - v i (finProdFinEquiv h)) ≤
        (1 + ε) *
          (physicalCopiedValue v B i i +
            (v i (finProdFinEquiv g) - v i (finProdFinEquiv h)))

/-- Chores swap-EF on physical nonnegative item costs. -/
def IsPhysicalCopiedChoresSwap {A Q : ℕ} (ε : ℝ)
    (c : Fin A → Fin (A * Q) → ℝ)
    (B : ReplicatedAssignment A Q) : Prop :=
  ∀ i j : Fin A,
    physicalCopiedValue c B i i ≤ physicalCopiedValue c B i j ∨
    ∃ h g : Fin A × Fin Q,
      B h = i ∧ B g = j ∧
      physicalCopiedValue c B i i -
          (c i (finProdFinEquiv h) - c i (finProdFinEquiv g)) ≤
        (1 + ε) *
          (physicalCopiedValue c B i j +
            (c i (finProdFinEquiv h) - c i (finProdFinEquiv g)))

/-- Physical Pareto optimality transports to the square type-value
form used by the replication theorem. -/
theorem replicatedPO_of_physicalCopiedPO
    {A Q : ℕ}
    (v : Fin A → Fin (A * Q) → ℝ)
    (w : Fin A → Fin A → ℝ)
    (hv : IsTypeConstantCopiedTable v w)
    (B : ReplicatedAssignment A Q)
    (hPO : IsPhysicalCopiedPO v B) :
    IsReplicatedPO w B := by
  refine ⟨hPO.1, ?_⟩
  intro C hC hdom
  apply hPO.2 C hC
  constructor
  · intro i
    rw [physicalCopiedValue_eq_replicatedValue v w hv B i i,
      physicalCopiedValue_eq_replicatedValue v w hv C i i]
    exact hdom.1 i
  · obtain ⟨i, hi⟩ := hdom.2
    refine ⟨i, ?_⟩
    rw [physicalCopiedValue_eq_replicatedValue v w hv B i i,
      physicalCopiedValue_eq_replicatedValue v w hv C i i]
    exact hi

/-- Physical goods EF1 transports to the square type-value relation. -/
theorem copiedGoodsEF1On_of_physical
    {A Q : ℕ} (ε : ℝ)
    (v : Fin A → Fin (A * Q) → ℝ)
    (w : Fin A → Fin A → ℝ)
    (hv : IsTypeConstantCopiedTable v w)
    (B : ReplicatedAssignment A Q)
    (hEF1 : IsPhysicalCopiedGoodsEF1 ε v B) :
    CopiedGoodsEF1On ε w B := by
  intro i j
  rcases hEF1 i j with hdirect | ⟨gc, hown, hremove⟩
  · left
    rwa [physicalCopiedValue_eq_replicatedValue v w hv B i j,
      physicalCopiedValue_eq_replicatedValue v w hv B i i] at hdirect
  · right
    refine ⟨gc, hown, ?_⟩
    rwa [physicalCopiedValue_eq_replicatedValue v w hv B i j,
      physicalCopiedValue_eq_replicatedValue v w hv B i i,
      hv i gc] at hremove

/-- Physical chores EF1 transports to the square cost relation. -/
theorem copiedChoresEF1On_of_physical
    {A Q : ℕ} (ε : ℝ)
    (c : Fin A → Fin (A * Q) → ℝ)
    (w : Fin A → Fin A → ℝ)
    (hc : IsTypeConstantCopiedTable c w)
    (B : ReplicatedAssignment A Q)
    (hEF1 : IsPhysicalCopiedChoresEF1 ε c B) :
    CopiedChoresEF1On ε w B := by
  intro i j
  rcases hEF1 i j with hdirect | ⟨gc, hown, hremove⟩
  · left
    rwa [physicalCopiedValue_eq_replicatedValue c w hc B i i,
      physicalCopiedValue_eq_replicatedValue c w hc B i j] at hdirect
  · right
    refine ⟨gc, hown, ?_⟩
    rwa [physicalCopiedValue_eq_replicatedValue c w hc B i i,
      physicalCopiedValue_eq_replicatedValue c w hc B i j,
      hc i gc] at hremove

/-- Physical goods swap-EF transports to the square value relation. -/
theorem copiedGoodsSwapOn_of_physical
    {A Q : ℕ} (ε : ℝ)
    (v : Fin A → Fin (A * Q) → ℝ)
    (w : Fin A → Fin A → ℝ)
    (hv : IsTypeConstantCopiedTable v w)
    (B : ReplicatedAssignment A Q)
    (hSwap : IsPhysicalCopiedGoodsSwap ε v B) :
    CopiedGoodsSwapOn ε w B := by
  intro i j
  rcases hSwap i j with hdirect | ⟨h, g, hh, hg, hswap⟩
  · left
    rwa [physicalCopiedValue_eq_replicatedValue v w hv B i j,
      physicalCopiedValue_eq_replicatedValue v w hv B i i] at hdirect
  · right
    refine ⟨h, g, hh, hg, ?_⟩
    rwa [physicalCopiedValue_eq_replicatedValue v w hv B i j,
      physicalCopiedValue_eq_replicatedValue v w hv B i i,
      hv i g, hv i h] at hswap

/-- Physical chores swap-EF transports to the square cost relation. -/
theorem copiedChoresSwapOn_of_physical
    {A Q : ℕ} (ε : ℝ)
    (c : Fin A → Fin (A * Q) → ℝ)
    (w : Fin A → Fin A → ℝ)
    (hc : IsTypeConstantCopiedTable c w)
    (B : ReplicatedAssignment A Q)
    (hSwap : IsPhysicalCopiedChoresSwap ε c B) :
    CopiedChoresSwapOn ε w B := by
  intro i j
  rcases hSwap i j with hdirect | ⟨h, g, hh, hg, hswap⟩
  · left
    rwa [physicalCopiedValue_eq_replicatedValue c w hc B i i,
      physicalCopiedValue_eq_replicatedValue c w hc B i j] at hdirect
  · right
    refine ⟨h, g, hh, hg, ?_⟩
    rwa [physicalCopiedValue_eq_replicatedValue c w hc B i i,
      physicalCopiedValue_eq_replicatedValue c w hc B i j,
      hc i h, hc i g] at hswap


/-- The exact value identity also transports Pareto optimality back to
the physical table. -/
theorem physicalCopiedPO_of_replicatedPO
    {A Q : ℕ}
    (v : Fin A → Fin (A * Q) → ℝ)
    (w : Fin A → Fin A → ℝ)
    (hv : IsTypeConstantCopiedTable v w)
    (B : ReplicatedAssignment A Q)
    (hPO : IsReplicatedPO w B) :
    IsPhysicalCopiedPO v B := by
  refine ⟨hPO.1, ?_⟩
  intro C hC hdom
  apply hPO.2 C hC
  constructor
  · intro i
    have hi := hdom.1 i
    rwa [physicalCopiedValue_eq_replicatedValue v w hv B i i,
      physicalCopiedValue_eq_replicatedValue v w hv C i i] at hi
  · obtain ⟨i, hi⟩ := hdom.2
    refine ⟨i, ?_⟩
    rwa [physicalCopiedValue_eq_replicatedValue v w hv B i i,
      physicalCopiedValue_eq_replicatedValue v w hv C i i] at hi

/-- Square-table goods EF1 is exactly physical-item goods EF1 for a
type-constant copied market. -/
theorem physicalCopiedGoodsEF1_of_copiedGoodsEF1On
    {A Q : ℕ} (ε : ℝ)
    (v : Fin A → Fin (A * Q) → ℝ)
    (w : Fin A → Fin A → ℝ)
    (hv : IsTypeConstantCopiedTable v w)
    (B : ReplicatedAssignment A Q)
    (hEF1 : CopiedGoodsEF1On ε w B) :
    IsPhysicalCopiedGoodsEF1 ε v B := by
  intro i j
  rcases hEF1 i j with hdirect | ⟨gc, hown, hremove⟩
  · left
    simpa only [physicalCopiedValue_eq_replicatedValue v w hv]
      using hdirect
  · right
    refine ⟨gc, hown, ?_⟩
    simpa only [physicalCopiedValue_eq_replicatedValue v w hv,
      hv i gc] using hremove

/-- Square-table chores EF1 is exactly physical-item chores EF1. -/
theorem physicalCopiedChoresEF1_of_copiedChoresEF1On
    {A Q : ℕ} (ε : ℝ)
    (c : Fin A → Fin (A * Q) → ℝ)
    (w : Fin A → Fin A → ℝ)
    (hc : IsTypeConstantCopiedTable c w)
    (B : ReplicatedAssignment A Q)
    (hEF1 : CopiedChoresEF1On ε w B) :
    IsPhysicalCopiedChoresEF1 ε c B := by
  intro i j
  rcases hEF1 i j with hdirect | ⟨gc, hown, hremove⟩
  · left
    simpa only [physicalCopiedValue_eq_replicatedValue c w hc]
      using hdirect
  · right
    refine ⟨gc, hown, ?_⟩
    simpa only [physicalCopiedValue_eq_replicatedValue c w hc,
      hc i gc] using hremove

/-- Square-table goods swap-EF is exactly physical-item goods swap-EF. -/
theorem physicalCopiedGoodsSwap_of_copiedGoodsSwapOn
    {A Q : ℕ} (ε : ℝ)
    (v : Fin A → Fin (A * Q) → ℝ)
    (w : Fin A → Fin A → ℝ)
    (hv : IsTypeConstantCopiedTable v w)
    (B : ReplicatedAssignment A Q)
    (hSwap : CopiedGoodsSwapOn ε w B) :
    IsPhysicalCopiedGoodsSwap ε v B := by
  intro i j
  rcases hSwap i j with hdirect | ⟨h, g, hh, hg, hswap⟩
  · left
    simpa only [physicalCopiedValue_eq_replicatedValue v w hv]
      using hdirect
  · right
    refine ⟨h, g, hh, hg, ?_⟩
    simpa only [physicalCopiedValue_eq_replicatedValue v w hv,
      hv i h, hv i g] using hswap

/-- Square-table chores swap-EF is exactly physical-item chores swap-EF. -/
theorem physicalCopiedChoresSwap_of_copiedChoresSwapOn
    {A Q : ℕ} (ε : ℝ)
    (c : Fin A → Fin (A * Q) → ℝ)
    (w : Fin A → Fin A → ℝ)
    (hc : IsTypeConstantCopiedTable c w)
    (B : ReplicatedAssignment A Q)
    (hSwap : CopiedChoresSwapOn ε w B) :
    IsPhysicalCopiedChoresSwap ε c B := by
  intro i j
  rcases hSwap i j with hdirect | ⟨h, g, hh, hg, hswap⟩
  · left
    simpa only [physicalCopiedValue_eq_replicatedValue c w hc]
      using hdirect
  · right
    refine ⟨h, g, hh, hg, ?_⟩
    simpa only [physicalCopiedValue_eq_replicatedValue c w hc,
      hc i h, hc i g] using hswap

end FairDivision.FE.Hardness
