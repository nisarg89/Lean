import FairDivision.Markets.HyllandZeckhauser.Support.HardnessReplicationCounts
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessReplicatedAssignmentWord
import Lax109476Proofs.RamPrimitiveBounds
import Mathlib.Tactic

/-!
# Exact rational aggregation of copied owners

This is the rational input to the common-gain LP. It is the same copy
count divided by Q as the manuscript's real aggregate. A finite prefix
of the physical copy labels supplies the natural counting-loop invariant.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ReplicatedRationalCounts

open Lax109476Proofs.RationalArithmeticBounds

/-- The source data retain the physical order of every labeled copy. -/
def ownerPrefix {A Q : ℕ} (B : ReplicatedAssignment A Q) (i g : Fin A) (r : ℕ) : ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin Q => c.val < r), if B (g, c) = i then 1 else 0

@[simp] theorem prefix_zero {A Q : ℕ} (B : ReplicatedAssignment A Q) (i g : Fin A) :
    ownerPrefix B i g 0 = 0 := by simp [ownerPrefix]

/-- Appending one literal copy label is precisely one owner comparison. -/
theorem prefix_succ {A Q : ℕ} (B : ReplicatedAssignment A Q) (i g : Fin A)
    (r : ℕ) (hr : r < Q) :
    ownerPrefix B i g (r + 1) = ownerPrefix B i g r + if B (g, ⟨r, hr⟩) = i then 1 else 0 := by
  have hSet : Finset.univ.filter (fun c : Fin Q => c.val < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter (fun c : Fin Q => c.val < r)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hc
      by_cases h : c.val < r
      · exact Or.inr h
      · left
        apply Fin.ext
        simp
        omega
    · rintro (rfl | hc)
      · exact Nat.lt_succ_self r
      · exact hc.trans (Nat.lt_succ_self r)
  unfold ownerPrefix
  rw [hSet, Finset.sum_insert (by simp)]
  omega

/-- No counter value exceeds the physical number of copies. -/
theorem prefix_le {A Q : ℕ} (B : ReplicatedAssignment A Q) (i g : Fin A) (r : ℕ) :
    ownerPrefix B i g r ≤ Q := by
  calc
    ownerPrefix B i g r ≤ ∑ _c ∈ Finset.univ.filter (fun c : Fin Q => c.val < r), (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro c hc
      split_ifs <;> omega
    _ = (Finset.univ.filter (fun c : Fin Q => c.val < r)).card := by simp
    _ ≤ Q := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

@[simp] theorem prefix_done {A Q : ℕ} (B : ReplicatedAssignment A Q) (i g : Fin A) :
    ownerPrefix B i g Q = copyCount B i g := by
  simp [ownerPrefix, copyCount]

def allocation {A Q : ℕ} (B : ReplicatedAssignment A Q) (i g : Fin A) : ℚ :=
  (copyCount B i g : ℚ) / Q

/-- The machine's rational matrix is exactly the manuscript's real matrix. -/
theorem allocation_cast {A Q : ℕ} (B : ReplicatedAssignment A Q) (i g : Fin A) :
    (allocation B i g : ℝ) = aggregateCopies B i g := by
  simp [allocation, aggregateCopies]

/-- Exact copied quotas give the required matching-domain property
for the actual common-gain call. -/
theorem allocation_matching {A Q : ℕ} (hQ : 0 < Q)
    (B : ReplicatedAssignment A Q) (hQuota : IsExactCopyQuota B) :
    IsMatchingFractional (fun i g => (allocation B i g : ℝ)) := by
  simpa only [allocation_cast] using aggregateCopies_matching hQ B hQuota

/-- Counting and division do not require an inflated coordinate cap. -/
theorem allocation_height {A Q : ℕ} (hQ : 0 < Q)
    (B : ReplicatedAssignment A Q) (i g : Fin A) : Height (allocation B i g) Q := by
  have hCount : copyCount B i g ≤ Q := by simpa using prefix_le B i g Q
  simpa [allocation, Lax109476Proofs.RamRational.fractionValue] using
    Lax109476Proofs.RamPrimitiveBounds.fractionValue_height 0 (copyCount B i g) Q Q hCount le_rfl hQ

/-- Literal row-major owner lookup used by the physical histogram. -/
theorem owner_word {A Q : ℕ} (B : ReplicatedAssignment A Q) (g : Fin A) (c : Fin Q) :
    (replicatedAssignmentValues B)[g.val * Q + c.val]? = some (B (g, c)).val := by
  have hIndex : (finProdFinEquiv (g, c)).val = g.val * Q + c.val := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  have hi : (finProdFinEquiv (g, c)).val < (replicatedAssignmentValues B).length := by
    simpa only [replicatedAssignmentValues, List.length_ofFn] using
      (finProdFinEquiv (g, c)).isLt
  rw [← hIndex, List.getElem?_eq_getElem hi]
  simp only [replicatedAssignmentValues, List.getElem_ofFn, Fin.eta,
    Equiv.symm_apply_apply]

end ReplicatedRationalCounts
end FairDivision.FE.Hardness
