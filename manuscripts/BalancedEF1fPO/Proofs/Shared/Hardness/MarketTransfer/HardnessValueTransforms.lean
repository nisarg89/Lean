import FairDivision.Markets.HyllandZeckhauser.Support.HardnessReplicatedPOCore

/-!
# Shift and scaling invariance under copied exact quotas

The FE hardness reductions shift all item values by a fixed constant and
multiply them by one fixed positive integer. Exact quotas make these
operations preserve the Pareto comparison relation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A constant shift adds `Q*c` to every copied bundle's utility. -/
theorem replicatedValue_add_const {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (hquota : IsExactCopyQuota B) (i j : Fin A) (c : ℝ) :
    replicatedValue (fun a g => w a g + c) B i j =
      replicatedValue w B i j + Q * c := by
  simp only [replicatedValue, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  have hcast : (∑ g : Fin A, (copyCount B j g : ℝ)) = Q := by
    exact_mod_cast hquota j
  rw [hcast]

/-- A constant positive scale multiplies every copied bundle's utility. -/
theorem replicatedValue_mul_const {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (i j : Fin A) (c : ℝ) :
    replicatedValue (fun a g => c * w a g) B i j =
      c * replicatedValue w B i j := by
  simp only [replicatedValue, mul_left_comm, Finset.mul_sum]

/-- Ordinary copied-market PO is unchanged by a uniform value shift. -/
theorem replicatedPO_add_const_iff {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (c : ℝ) :
    IsReplicatedPO (fun i g => w i g + c) B ↔ IsReplicatedPO w B := by
  constructor
  · rintro ⟨hB, hPO⟩
    refine ⟨hB, ?_⟩
    intro C hC ⟨hweak, i, hstrict⟩
    apply hPO C hC
    constructor
    · intro j
      rw [replicatedValue_add_const w B hB j j c,
        replicatedValue_add_const w C hC j j c]
      simpa only [add_comm] using add_le_add_right (hweak j) (Q * c)
    · refine ⟨i, ?_⟩
      rw [replicatedValue_add_const w B hB i i c,
        replicatedValue_add_const w C hC i i c]
      simpa only [add_comm] using add_lt_add_right hstrict (Q * c)
  · rintro ⟨hB, hPO⟩
    refine ⟨hB, ?_⟩
    intro C hC ⟨hweak, i, hstrict⟩
    apply hPO C hC
    constructor
    · intro j
      have h := hweak j
      rw [replicatedValue_add_const w B hB j j c,
        replicatedValue_add_const w C hC j j c] at h
      exact (add_le_add_iff_right (Q * c)).mp h
    · refine ⟨i, ?_⟩
      rw [replicatedValue_add_const w B hB i i c,
        replicatedValue_add_const w C hC i i c] at hstrict
      exact (add_lt_add_iff_right (Q * c)).mp hstrict

/-- Positive scaling preserves ordinary copied-market PO. -/
theorem replicatedPO_mul_const_iff {A Q : ℕ}
    (w : Fin A → Fin A → ℝ) (B : ReplicatedAssignment A Q)
    (c : ℝ) (hc : 0 < c) :
    IsReplicatedPO (fun i g => c * w i g) B ↔ IsReplicatedPO w B := by
  constructor
  · rintro ⟨hB, hPO⟩
    refine ⟨hB, ?_⟩
    intro C hC ⟨hweak, i, hstrict⟩
    apply hPO C hC
    constructor
    · intro j
      rw [replicatedValue_mul_const w B j j c,
        replicatedValue_mul_const w C j j c]
      exact mul_le_mul_of_nonneg_left (hweak j) (le_of_lt hc)
    · exact ⟨i, by
        rw [replicatedValue_mul_const w B i i c,
          replicatedValue_mul_const w C i i c]
        exact mul_lt_mul_of_pos_left hstrict hc⟩
  · rintro ⟨hB, hPO⟩
    refine ⟨hB, ?_⟩
    intro C hC ⟨hweak, i, hstrict⟩
    apply hPO C hC
    constructor
    · intro j
      have h := hweak j
      rw [replicatedValue_mul_const w B j j c,
        replicatedValue_mul_const w C j j c] at h
      exact (mul_le_mul_iff_of_pos_left hc).mp h
    · refine ⟨i, ?_⟩
      have h := hstrict
      rw [replicatedValue_mul_const w B i i c,
        replicatedValue_mul_const w C i i c] at h
      exact (mul_lt_mul_iff_of_pos_left hc).mp h

end FairDivision.FE.Hardness
