import FairDivision.Markets.FiniteAllocations.DivisibleAtMostRow

/-!
# Budget-feasible rows in the divisible pseudo-market

At a common finite price vector, an agent may consume a nonnegative bundle
of mass at most `q` and expenditure at most `budget`. The zero bundle keeps
this set nonempty at every price. These compact-convex and closed-graph facts
are the geometric input to the demand correspondence.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The common-price expenditure of one fractional bundle. -/
def divisibleBundleCost {m : ℕ} (p z : Fin m → ℝ) : ℝ :=
  ∑ g : Fin m, p g * z g

/-- Individual budget-feasible consumption in the at-most-mass domain. -/
def divisibleBudgetRow (m : ℕ) (q budget : ℝ)
    (p : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {z | z ∈ divisibleAtMostRow m q ∧ divisibleBundleCost p z ≤ budget}

theorem divisibleBundleCost_continuous {m : ℕ} (p : Fin m → ℝ) :
    Continuous (divisibleBundleCost p) := by
  unfold divisibleBundleCost
  exact continuous_finset_sum _ (fun g _ =>
    continuous_const.mul (continuous_apply g))

theorem divisibleBundleCost_joint_continuous {m : ℕ} :
    Continuous (fun t : (Fin m → ℝ) × (Fin m → ℝ) =>
      divisibleBundleCost t.1 t.2) := by
  unfold divisibleBundleCost
  exact continuous_finset_sum _ (fun g _ =>
    ((continuous_apply g).comp continuous_fst).mul
      ((continuous_apply g).comp continuous_snd))

theorem divisibleBudgetRow_nonempty (m : ℕ) (q budget : ℝ)
    (hq : 0 ≤ q) (hbudget : 0 ≤ budget) (p : Fin m → ℝ) :
    (divisibleBudgetRow m q budget p).Nonempty := by
  refine ⟨0, ?_⟩
  change (0 : Fin m → ℝ) ∈ divisibleAtMostRow m q ∧
    divisibleBundleCost p 0 ≤ budget
  constructor
  · change (∀ g : Fin m, 0 ≤ (0 : Fin m → ℝ) g) ∧
      (∑ g : Fin m, (0 : Fin m → ℝ) g) ≤ q
    simp [hq]
  · simp [divisibleBundleCost, hbudget]

theorem divisibleBudgetRow_isClosed (m : ℕ) (q budget : ℝ)
    (p : Fin m → ℝ) : IsClosed (divisibleBudgetRow m q budget p) := by
  have hcost : IsClosed {z : Fin m → ℝ | divisibleBundleCost p z ≤ budget} :=
    isClosed_le (divisibleBundleCost_continuous p) continuous_const
  change IsClosed (divisibleAtMostRow m q ∩
    {z : Fin m → ℝ | divisibleBundleCost p z ≤ budget})
  exact (divisibleAtMostRow_isClosed m q).inter hcost

theorem divisibleBudgetRow_isCompact (m : ℕ) (q budget : ℝ)
    (hq : 0 ≤ q) (p : Fin m → ℝ) :
    IsCompact (divisibleBudgetRow m q budget p) := by
  have hsubset : divisibleBudgetRow m q budget p ⊆ divisibleAtMostRow m q :=
    fun _ hz => hz.1
  exact (divisibleAtMostRow_isCompact m q hq).of_isClosed_subset
    (divisibleBudgetRow_isClosed m q budget p) hsubset

theorem divisibleBudgetRow_convex (m : ℕ) (q budget : ℝ)
    (p : Fin m → ℝ) : Convex ℝ (divisibleBudgetRow m q budget p) := by
  intro x hx y hy a b ha hb hab
  change (a • x + b • y) ∈ divisibleAtMostRow m q ∧
    divisibleBundleCost p (a • x + b • y) ≤ budget
  constructor
  · exact (divisibleAtMostRow_convex m q) hx.1 hy.1 ha hb hab
  · simp only [divisibleBundleCost, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, mul_left_comm, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc
      a * (∑ g : Fin m, p g * x g) +
          b * (∑ g : Fin m, p g * y g) ≤ a * budget + b * budget :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = budget := by rw [← add_mul, hab, one_mul]

/-- The graph of budget feasibility is closed as prices vary. -/
theorem divisibleBudgetRow_closedGraph (m : ℕ) (q budget : ℝ) :
    IsClosed {t : (Fin m → ℝ) × (Fin m → ℝ) |
      t.2 ∈ divisibleBudgetRow m q budget t.1} := by
  have hrow : IsClosed {t : (Fin m → ℝ) × (Fin m → ℝ) |
      t.2 ∈ divisibleAtMostRow m q} :=
    (divisibleAtMostRow_isClosed m q).preimage continuous_snd
  have hcost : IsClosed {t : (Fin m → ℝ) × (Fin m → ℝ) |
      divisibleBundleCost t.1 t.2 ≤ budget} :=
    isClosed_le divisibleBundleCost_joint_continuous continuous_const
  change IsClosed ({t : (Fin m → ℝ) × (Fin m → ℝ) |
      t.2 ∈ divisibleAtMostRow m q} ∩
    {t : (Fin m → ℝ) × (Fin m → ℝ) |
      divisibleBundleCost t.1 t.2 ≤ budget})
  exact hrow.inter hcost

end FairDivision.FE
