import FairDivision.Markets.HyllandZeckhauser.Support.HardnessReplicationCounts

/-!
# Pareto comparison after copying goods

This module isolates the algebraic use of the manuscript's floor-and-complete
rounding construction. The required rounding property is an explicit premise
here; a subsequent module must prove it before the replication lemma or any
hardness endpoint can be called unconditional.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Utility of a copied integral bundle, expressed by its type counts. -/
def replicatedValue {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (i j : Fin A) : ℝ :=
  ∑ g : Fin A, (copyCount B j g : ℝ) * w i g

/-- Ordinary integral Pareto optimality under exact copied quotas. -/
def IsReplicatedPO {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q) : Prop :=
  IsExactCopyQuota B ∧
  ∀ C : ReplicatedAssignment A Q, IsExactCopyQuota C →
    ¬ ((∀ i : Fin A, replicatedValue w B i i ≤ replicatedValue w C i i) ∧
      ∃ i : Fin A, replicatedValue w B i i < replicatedValue w C i i)

/-- A separate floor-and-complete theorem will supply this rounding property
for nonnegative unit-bounded source values. -/
def HasReplicatedRounding (A Q : ℕ)
    (w : Fin A → Fin A → ℝ) : Prop :=
  ∀ y : Fin A → Fin A → ℝ, IsMatchingFractional y →
    ∃ C : ReplicatedAssignment A Q, IsExactCopyQuota C ∧
      ∀ i : Fin A,
        Q * crossValue w y i i - A ≤ replicatedValue w C i i

/-- The fractional aggregate has exactly the copied allocation's utility
scaled by `1/Q`. -/
theorem aggregateCopies_crossValue {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (i j : Fin A) :
    crossValue w (aggregateCopies B) i j = replicatedValue w B i j / Q := by
  unfold crossValue aggregateCopies replicatedValue
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro g _
  ring

/-- Conditional core of `lem:replicated-integral-po`: once the quantitative
rounding construction is proved, ordinary integral PO bounds every common
fractional improvement. The manuscript states the weaker bound `2A/Q`; this
core gives `A/Q` from the same rounding loss. -/
theorem commonImprovementAtMost_of_replicatedPO_and_rounding
    {A Q : ℕ} (hA : 0 < A) (hQ : 0 < Q)
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (hPO : IsReplicatedPO w B)
    (hround : HasReplicatedRounding A Q w) :
    CommonImprovementAtMost ((A : ℝ) / Q) w (aggregateCopies B) := by
  intro y hy
  obtain ⟨C, hC, hgain⟩ := hround y hy
  by_contra hnone
  have hall : ∀ i : Fin A,
      (A : ℝ) / Q < crossValue w y i i -
        crossValue w (aggregateCopies B) i i := by
    intro i
    exact (not_le.mp (not_exists.mp hnone i))
  have hCgt (i : Fin A) :
      replicatedValue w B i i < replicatedValue w C i i := by
    have hagg := aggregateCopies_crossValue w B i i
    have hlow := hgain i
    have hstrict := hall i
    have hQreal : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
    rw [hagg] at hstrict
    have hsum :
        ((A : ℝ) + replicatedValue w B i i) / Q <
          crossValue w y i i := by
      rw [add_div]
      linarith
    have hmult := (div_lt_iff₀ hQreal).mp hsum
    nlinarith
  exact hPO.2 C hC ⟨fun i => le_of_lt (hCgt i),
    ⟨⟨0, hA⟩, hCgt ⟨0, hA⟩⟩⟩

end FairDivision.FE.Hardness
