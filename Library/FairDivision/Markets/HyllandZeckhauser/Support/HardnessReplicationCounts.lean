import FairDivision.Markets.Matching.HardnessMatchingBasics

/-!
# Exact copy counts in the FE hardness reduction

An integral assignment of `Q` labeled copies of each of `A` original goods
induces a fractional `A × A` matching allocation by dividing the number of
copies of each type assigned to each agent by `Q`. These identities are the
first step of the manuscript's replication lemma.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A copied market assigns each pair `(original good, copy label)` to an
agent. -/
abbrev ReplicatedAssignment (A Q : ℕ) := Fin A × Fin Q → Fin A

/-- Number of copies of original good `g` assigned to agent `i`. -/
def copyCount {A Q : ℕ} (B : ReplicatedAssignment A Q)
    (i g : Fin A) : ℕ :=
  ∑ c : Fin Q, if B (g, c) = i then 1 else 0

/-- Exact balancedness in the copied market: each agent receives `Q` items. -/
def IsExactCopyQuota {A Q : ℕ} (B : ReplicatedAssignment A Q) : Prop :=
  ∀ i : Fin A, ∑ g : Fin A, copyCount B i g = Q

/-- Fractional type counts obtained from an integral copied allocation. -/
noncomputable def aggregateCopies {A Q : ℕ}
    (B : ReplicatedAssignment A Q) (i g : Fin A) : ℝ :=
  (copyCount B i g : ℝ) / Q

/-- Every original good contributes exactly `Q` copies, regardless of their
recipients. -/
theorem sum_copyCount_agent {A Q : ℕ}
    (B : ReplicatedAssignment A Q) (g : Fin A) :
    (∑ i : Fin A, copyCount B i g) = Q := by
  calc
    (∑ i : Fin A, copyCount B i g) =
        ∑ c : Fin Q, ∑ i : Fin A, if B (g, c) = i then 1 else 0 := by
          simp only [copyCount]
          exact Finset.sum_comm
    _ = ∑ _c : Fin Q, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro c _
      simp
    _ = Q := by simp

/-- The aggregate has nonnegative entries. -/
theorem aggregateCopies_nonneg {A Q : ℕ}
    (B : ReplicatedAssignment A Q) (i g : Fin A) :
    0 ≤ aggregateCopies B i g := by
  unfold aggregateCopies
  positivity

/-- Each original good has unit supply in the aggregate. -/
theorem aggregateCopies_column {A Q : ℕ} (hQ : 0 < Q)
    (B : ReplicatedAssignment A Q) (g : Fin A) :
    ∑ i : Fin A, aggregateCopies B i g = 1 := by
  simp only [aggregateCopies, ← Finset.sum_div, ← Nat.cast_sum]
  rw [sum_copyCount_agent B g]
  norm_num [Nat.ne_of_gt hQ]

/-- Exact copied quotas become unit row masses. -/
theorem aggregateCopies_row {A Q : ℕ} (hQ : 0 < Q)
    (B : ReplicatedAssignment A Q) (hquota : IsExactCopyQuota B)
    (i : Fin A) :
    ∑ g : Fin A, aggregateCopies B i g = 1 := by
  simp only [aggregateCopies, ← Finset.sum_div, ← Nat.cast_sum]
  rw [hquota i]
  norm_num [Nat.ne_of_gt hQ]

/-- A copied exact-quota allocation aggregates to a doubly stochastic
fractional matching allocation. -/
theorem aggregateCopies_matching {A Q : ℕ} (hQ : 0 < Q)
    (B : ReplicatedAssignment A Q) (hquota : IsExactCopyQuota B) :
    IsMatchingFractional (aggregateCopies B) := by
  exact ⟨aggregateCopies_nonneg B,
    aggregateCopies_row hQ B hquota,
    aggregateCopies_column hQ B⟩

/-- Every integer type-count matrix whose columns total `Q` can be realized
by assigning the `Q` labeled copies of each good to agents. -/
theorem exists_replicatedAssignment_of_counts {A Q : ℕ}
    (D : Fin A → Fin A → ℕ)
    (hcol : ∀ g : Fin A, ∑ i : Fin A, D i g = Q) :
    ∃ B : ReplicatedAssignment A Q,
      ∀ i g : Fin A, copyCount B i g = D i g := by
  classical
  let e (g : Fin A) : (Σ i : Fin A, Fin (D i g)) ≃ Fin Q :=
    Fintype.equivOfCardEq (by
      simp [hcol g])
  let B : ReplicatedAssignment A Q := fun gc => ((e gc.1).symm gc.2).1
  refine ⟨B, ?_⟩
  intro i g
  change (∑ c : Fin Q,
    if ((e g).symm c).1 = i then 1 else 0) = D i g
  calc
    (∑ c : Fin Q, if ((e g).symm c).1 = i then 1 else 0) =
      ∑ t : (Σ a : Fin A, Fin (D a g)), if t.1 = i then 1 else 0 := by
        exact Fintype.sum_equiv (e g).symm _ _ (fun _ => rfl)
    _ = D i g := by
      rw [Fintype.sum_sigma]
      calc
        (∑ a : Fin A, ∑ _u : Fin (D a g), if a = i then 1 else 0) =
          ∑ a : Fin A, if a = i then D a g else 0 := by
            apply Finset.sum_congr rfl
            intro a _
            by_cases ha : a = i <;> simp [ha]
        _ = D i g := by simp

/-- Realizing a count matrix with both marginals `Q` gives exact quotas. -/
theorem exactCopyQuota_of_counts {A Q : ℕ}
    (D : Fin A → Fin A → ℕ)
    (hrow : ∀ i : Fin A, ∑ g : Fin A, D i g = Q)
    (B : ReplicatedAssignment A Q)
    (hB : ∀ i g : Fin A, copyCount B i g = D i g) :
    IsExactCopyQuota B := by
  intro i
  simpa only [hB] using hrow i

end FairDivision.FE.Hardness
