import FairDivision.Finite.AllocationFlagHallRows
import FairDivision.Topology.NerveConnectivity.BarycentricInverseRelabel

/-! Continuous column scores on the allocation flag complex. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.Finite.AllocationFlagHallMap

open FairDivision AllocationFlag SafePositionMatching FairDivision.Topology.NerveConnectivity

/-- Mix the safe rows using the barycentric subdivision weights. -/
noncomputable def hallMatrix {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (x : FlagPoint n m) : Matrix (Fin n) (Fin n) ℝ :=
  fun i s => ∑ F : Finset (Allocation n m), faceInverseWeight F x.1 * safeRow (v i) F s

/-- Subtract one from the column mass at every label. -/
noncomputable def hallScore {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (x : FlagPoint n m) (s : Fin n) : ℝ := (∑ i, hallMatrix v x i s) - 1
private theorem hallMatrix_nonneg {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (x : FlagPoint n m) (i s : Fin n) : 0 ≤ hallMatrix v x i s := by
  unfold hallMatrix
  exact Finset.sum_nonneg fun F _ => mul_nonneg (faceInverseWeight_nonneg F x.1) (safeRow_nonneg _ _ _)

theorem hallMatrix_rows {n m : ℕ} (hn : 0 < n) (v : Fin n → Finset (Fin m) → ℝ)
    (x : FlagPoint n m) : ∀ i, ∑ s, hallMatrix v x i s = 1 := by
  intro i
  unfold hallMatrix
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ = ∑ F : Finset (Allocation n m), faceInverseWeight F x.1 := by
      apply Finset.sum_congr rfl
      intro F _
      by_cases hf : 0 < faceInverseWeight F x.1
      · have hF := faceInverseSupport_mem_complex (smallAllocationComplex n m) x F
          ((mem_faceInverseSupport_iff x.1 F).2 hf)
        rw [safeRow_sum hn _ _ hF, mul_one]
      · have hzero := le_antisymm (le_of_not_gt hf) (faceInverseWeight_nonneg F x.1)
        rw [hzero, zero_mul]
    _ = _ := faceInverseWeight_sum_eq_one x.1

theorem hallMatrix_support {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (x : FlagPoint n m) :
    ∃ F : Finset (Allocation n m), F ∈ smallAllocationComplex n m ∧
      ∀ i s, 0 < hallMatrix v x i s → CommonSafe (v i) F s := by
  classical
  let C := faceInverseSupport x.1
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image C Finset.card (faceInverseSupport_nonempty x.1)
  have hchain := faceInverseSupport_chain x.1
  have hsub (G : Finset (Allocation n m)) (hG : G ∈ C) : F ⊆ G := by
    rcases hchain.total hF hG with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmin G hG)).symm.subset
  refine ⟨F, faceInverseSupport_mem_complex (smallAllocationComplex n m) x F hF, ?_⟩
  intro i s h
  obtain ⟨G, _, hG⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun G _ => mul_nonneg (faceInverseWeight_nonneg G x.1) (safeRow_nonneg (v i) G s))).1 h
  have hwt : 0 < faceInverseWeight G x.1 := by
    contrapose! hG
    exact mul_nonpos_of_nonpos_of_nonneg hG (safeRow_nonneg _ _ _)
  have hrow : 0 < safeRow (v i) G s := by
    contrapose! hG
    exact mul_nonpos_of_nonneg_of_nonpos (faceInverseWeight_nonneg _ _) hG
  have hsafe := safeRow_pos _ _ _ hrow
  intro A hA other
  exact hsafe A (hsub G ((mem_faceInverseSupport_iff x.1 G).2 hwt) hA) other

theorem hallScore_continuous {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ) :
    Continuous (hallScore v) := by
  apply continuous_pi
  intro s
  refine Continuous.sub ?_ continuous_const
  unfold hallMatrix
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro F _
  exact ((faceInverseWeight_continuous F).comp continuous_subtype_val).mul continuous_const

theorem hallScore_sum_zero {n m : ℕ} (hn : 0 < n) (v : Fin n → Finset (Fin m) → ℝ)
    (x : FlagPoint n m) : ∑ s, hallScore v x s = 0 := by
  unfold hallScore
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp only [hallMatrix_rows hn v x, sub_self]

theorem exists_fair_of_hallScore_zero {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ) (x : FlagPoint n m) (h : hallScore v x = 0) :
    ∃ A : Allocation n m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A := by
  have hM : hallMatrix v x ∈ doublyStochastic ℝ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.2 ⟨hallMatrix_nonneg _ _, hallMatrix_rows hn v x, ?_⟩
    intro s
    exact sub_eq_zero.mp (congrFun h s)
  obtain ⟨F, hF, hsupport⟩ := hallMatrix_support v x
  obtain ⟨perm, hall⟩ := exists_isEF11_of_doublyStochastic v F (hallMatrix v x) hM hsupport
  obtain ⟨A, hA⟩ := hF.1
  have hg := (good_relabel_iff perm.symm A).2 (hF.2.1 A hA)
  exact ⟨relabelAllocation perm.symm A, hg.1, hg.2, hall A hA⟩

theorem hallScore_relabel {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (p : Equiv.Perm (Fin n)) (x y : FlagPoint n m) (h : y.1 = relabelWeights p x.1) :
    hallScore v y = fun s => hallScore v x (p.symm s) := by
  let allocationPerm : Equiv.Perm (Allocation n m) := relabelAllocation p
  let facePerm : Equiv.Perm (Finset (Allocation n m)) := allocationPerm.finsetCongr
  have hweight : y.1.val ∘ allocationPerm.toEmbedding = x.1.val := by
    rw [h]
    funext A
    change x.1.val (allocationPerm.symm (allocationPerm A)) = x.1.val A
    rw [Equiv.symm_apply_apply]
  have hentry (i s : Fin n) : hallMatrix v y i (p s) = hallMatrix v x i s := by
    unfold hallMatrix
    calc
      _ = ∑ F : Finset (Allocation n m),
          faceInverseWeight (facePerm F) y.1 * safeRow (v i) (facePerm F) (p s) :=
        (Equiv.sum_comp facePerm (fun F => faceInverseWeight F y.1 * safeRow (v i) F (p s))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro F _
        change faceInverseWeight (F.map allocationPerm.toEmbedding) y.1 *
          safeRow (v i) (F.map allocationPerm.toEmbedding) (p s) = _
        rw [BarycentricInverseRelabel.inverse_weight_map allocationPerm F x.1 y.1 hweight,
          safeRow_relabel p]
  funext s
  change (∑ i, hallMatrix v y i s) - 1 = (∑ i, hallMatrix v x i (p.symm s)) - 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Equiv.apply_symm_apply] using hentry i (p.symm s)

end FairDivision.Finite.AllocationFlagHallMap
