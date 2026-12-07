import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessFairnessArithmetic
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessValueTransforms
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessReplicatedPO

/-!
# Approximate EF1 in the copied market

This follows the goods and chores clauses of manuscript Definition
`def:approximate-fairness`. An item is an original type paired with a copy
label. The resulting inequalities are translated to additive envy after
aggregation; the labels have no effect on utility.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Approximate goods EF1 for a copied allocation: either no envy, or one
item can be deleted from the target bundle before comparing. -/
def CopiedGoodsApproxEF1 {A Q : ℕ} (ε : ℝ)
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q) : Prop :=
  ∀ i j : Fin A,
    replicatedValue (goodsShift w) B i j ≤
        (1 + ε) * replicatedValue (goodsShift w) B i i ∨
    ∃ gc : Fin A × Fin Q, B gc = j ∧
      replicatedValue (goodsShift w) B i j - goodsShift w i gc.1 ≤
        (1 + ε) * replicatedValue (goodsShift w) B i i

/-- Approximate chores EF1, written with nonnegative costs. Deleting one
item from the envier's own bundle may eliminate cost envy. -/
def CopiedChoresApproxEF1 {A Q : ℕ} (ε : ℝ)
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q) : Prop :=
  ∀ i j : Fin A,
    replicatedValue (choresCost w) B i i ≤
        replicatedValue (choresCost w) B i j ∨
    ∃ gc : Fin A × Fin Q, B gc = i ∧
      replicatedValue (choresCost w) B i i - choresCost w i gc.1 ≤
        (1 + ε) * replicatedValue (choresCost w) B i j

/-- Every copied bundle has source utility between zero and its quota. -/
theorem replicatedValue_unit_interval {A Q : ℕ}
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (hquota : IsExactCopyQuota B)
    (i j : Fin A) :
    0 ≤ replicatedValue w B i j ∧ replicatedValue w B i j ≤ Q := by
  constructor
  · unfold replicatedValue
    exact Finset.sum_nonneg (fun g _ =>
      mul_nonneg (Nat.cast_nonneg _) (hw i g).1)
  · unfold replicatedValue
    calc
      (∑ g : Fin A, (copyCount B j g : ℝ) * w i g) ≤
          ∑ g : Fin A, (copyCount B j g : ℝ) := by
            apply Finset.sum_le_sum
            intro g _
            have hcount : 0 ≤ (copyCount B j g : ℝ) := Nat.cast_nonneg _
            nlinarith [mul_nonneg hcount (sub_nonneg.mpr (hw i g).2)]
      _ = Q := by
        rw [← Nat.cast_sum, hquota j]

/-- The copied goods value is the source value plus one per item. -/
theorem replicatedValue_goodsShift {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (hquota : IsExactCopyQuota B) (i j : Fin A) :
    replicatedValue (goodsShift w) B i j =
      replicatedValue w B i j + Q := by
  change replicatedValue (fun a g => w a g + 1) B i j =
    replicatedValue w B i j + Q
  simpa using replicatedValue_add_const w B hquota i j 1

/-- The copied chore cost is two per item minus source value. -/
theorem replicatedValue_choresCost {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (hquota : IsExactCopyQuota B) (i j : Fin A) :
    replicatedValue (choresCost w) B i j =
      2 * Q - replicatedValue w B i j := by
  unfold replicatedValue choresCost
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul]
  have hcast : (∑ g : Fin A, (copyCount B j g : ℝ)) = Q := by
    exact_mod_cast hquota j
  rw [hcast]
  ring

/-- Approximate goods EF1 on the copies gives the manuscript's source envy
bound before division by `Q`. -/
theorem copiedGoodsEF1_source_envy_bound {A Q : ℕ}
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (hquota : IsExactCopyQuota B)
    (ε : ℝ) (hε : 0 ≤ ε) (hfair : CopiedGoodsApproxEF1 ε w B)
    (i j : Fin A) :
    replicatedValue w B i j - replicatedValue w B i i ≤
      2 * ε * Q + 2 := by
  have hown := (replicatedValue_unit_interval w hw B hquota i i).2
  have hnum : replicatedValue w B i j + Q - 2 ≤
      (1 + ε) * (replicatedValue w B i i + Q) := by
    rcases hfair i j with hno | ⟨gc, _, hdel⟩
    · rw [replicatedValue_goodsShift w B hquota i j,
        replicatedValue_goodsShift w B hquota i i] at hno
      linarith
    · rw [replicatedValue_goodsShift w B hquota i j,
        replicatedValue_goodsShift w B hquota i i] at hdel
      have hitem : goodsShift w i gc.1 ≤ 2 := by
        unfold goodsShift
        linarith [(hw i gc.1).2]
      linarith
  exact goodsEF1_source_envy_bound _ _ _ _ hε hown hnum

/-- Approximate chores EF1 on the copies gives the same source envy bound. -/
theorem copiedChoresEF1_source_envy_bound {A Q : ℕ}
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q) (hquota : IsExactCopyQuota B)
    (ε : ℝ) (hε : 0 ≤ ε) (hfair : CopiedChoresApproxEF1 ε w B)
    (i j : Fin A) :
    replicatedValue w B i j - replicatedValue w B i i ≤
      2 * ε * Q + 2 := by
  have hother := (replicatedValue_unit_interval w hw B hquota i j).1
  have hotherUpper := (replicatedValue_unit_interval w hw B hquota i j).2
  have hcost : 0 ≤ 2 * (Q : ℝ) - replicatedValue w B i j := by
    have hQ : 0 ≤ (Q : ℝ) := Nat.cast_nonneg _
    linarith
  have hnum : (2 * Q - replicatedValue w B i i) - 2 ≤
      (1 + ε) * (2 * Q - replicatedValue w B i j) := by
    rcases hfair i j with hno | ⟨gc, _, hdel⟩
    · rw [replicatedValue_choresCost w B hquota i i,
        replicatedValue_choresCost w B hquota i j] at hno
      nlinarith [mul_nonneg hε hcost]
    · rw [replicatedValue_choresCost w B hquota i i,
        replicatedValue_choresCost w B hquota i j] at hdel
      have hitem : choresCost w i gc.1 ≤ 2 := by
        unfold choresCost
        linarith [(hw i gc.1).1]
      linarith
  exact choresEF1_source_envy_bound _ _ _ _ hε hother hnum

end FairDivision.FE.Hardness
