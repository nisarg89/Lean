import FairDivision.Finite.Fractional
import FairDivision.Finite.ProjectedAllocation

/-! Zero-cost admissible rounding of the items-two overlap matrix. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum

open Matrix
open scoped BigOperators

noncomputable def roundingEpsilon (n m : ℕ) : ℝ :=
  1 / (2 * ((n : ℝ) + 1) * ((m : ℝ) + 1))

noncomputable def roundingCost {n m : ℕ} (ε : ℝ) (x y : Fin n → Fin m → ℝ) : ℝ :=
  (∑ g, ∑ i, if 1 - ε < x i g then 1 - y i g else 0) +
    ∑ g, ∑ i, if x i g < ε then y i g else 0

private theorem mandatory_unique {n m : ℕ} {ε : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : IsBalancedFractional x) (hε : ε ≤ 1 / 2)
    {i j : Fin n} {g : Fin m} (hi : 1 - ε < x i g) (hj : 1 - ε < x j g) : i = j := by
  classical
  by_contra hij
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i, j} : Finset (Fin n)))
    (f := fun a => x a g) (fun a _ _ => hx.1 a g)
  rw [hx.2.1 g] at hle
  simp [hij] at hle
  linarith

theorem roundingCost_fractional_le {n m : ℕ} {ε : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : IsBalancedFractional x) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2) :
    roundingCost ε x x ≤ (m : ℝ) * ε + (n : ℝ) * m * ε := by
  classical
  have hmandatory (g : Fin m) :
      (∑ i, if 1 - ε < x i g then 1 - x i g else 0) ≤ ε := by
    by_cases hex : ∃ i, 1 - ε < x i g
    · obtain ⟨i, hi⟩ := hex
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left hi]
        linarith
      · intro j _ hji
        exact ite_eq_right (fun hj => hji (mandatory_unique hx hhalf hj hi))
      · simp
    · simpa [not_exists.mp hex] using hε
  have hlow (g : Fin m) :
      (∑ i, if x i g < ε then x i g else 0) ≤ (n : ℝ) * ε := by
    calc
      _ ≤ ∑ _i : Fin n, ε := Finset.sum_le_sum (fun i _ => by split_ifs <;> linarith)
      _ = _ := by simp
  unfold roundingCost
  calc
    _ ≤ (∑ _g : Fin m, ε) + ∑ _g : Fin m, (n : ℝ) * ε :=
      add_le_add (Finset.sum_le_sum fun g _ => hmandatory g)
        (Finset.sum_le_sum fun g _ => hlow g)
    _ = _ := by simp; ring

theorem roundingCost_fractional_lt_one {n m : ℕ} {x : Fin n → Fin m → ℝ}
    (hx : IsBalancedFractional x) : roundingCost (roundingEpsilon n m) x x < 1 := by
  let denom : ℝ := 2 * ((n : ℝ) + 1) * ((m : ℝ) + 1)
  have hd : 0 < denom := by dsimp [denom]; positivity
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hm : 0 ≤ (m : ℝ) := by positivity
  have hnm : 0 ≤ (n : ℝ) * m := mul_nonneg hn hm
  have hε : 0 ≤ roundingEpsilon n m := by unfold roundingEpsilon; positivity
  have hhalf : roundingEpsilon n m ≤ 1 / 2 := by
    change 1 / denom ≤ 1 / 2
    apply (div_le_iff₀ hd).2
    dsimp [denom]
    nlinarith
  apply (roundingCost_fractional_le hx hε hhalf).trans_lt
  change (m : ℝ) * (1 / denom) + (n : ℝ) * m * (1 / denom) < 1
  rw [mul_one_div, mul_one_div, ← add_div]
  apply (div_lt_iff₀ hd).2
  dsimp [denom]
  nlinarith

/-- Balance and the two overlap conditions for every rounded bundle. -/
def IsAdmissibleRounding {n m : ℕ} (ε : ℝ) (x : Fin n → Fin m → ℝ)
    (A : Allocation n m) : Prop :=
  IsBalanced A ∧ (∀ i g, 1 - ε < x i g → A g = i) ∧ ∀ g, ε ≤ x (A g) g

private theorem entry_le_sum {n m : ℕ} {f : Fin m → Fin n → ℝ}
    (hf : ∀ g i, 0 ≤ f g i) (g : Fin m) (i : Fin n) :
    f g i ≤ ∑ h, ∑ j, f h j :=
  (Finset.single_le_sum (fun j _ => hf g j) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (fun h _ => Finset.sum_nonneg (fun j _ => hf h j))
      (Finset.mem_univ g))

theorem admissible_rounding_of_integral_cost_lt_one {n m : ℕ} {ε : ℝ}
    {x : Fin n → Fin m → ℝ} {A : Allocation n m} (hA : IsBalanced A)
    (hcost : roundingCost ε x (integralFractional A) < 1) :
    IsAdmissibleRounding ε x A ∧ roundingCost ε x (integralFractional A) = 0 := by
  classical
  let missed (g : Fin m) (i : Fin n) :=
    if 1 - ε < x i g then 1 - integralFractional A i g else 0
  let used (g : Fin m) (i : Fin n) :=
    if x i g < ε then integralFractional A i g else 0
  change (∑ g, ∑ i, missed g i) + (∑ g, ∑ i, used g i) < 1 at hcost
  have hmissed_nonneg (g : Fin m) (i : Fin n) : 0 ≤ missed g i := by
    dsimp [missed, integralFractional]
    split_ifs <;> norm_num
  have hused_nonneg (g : Fin m) (i : Fin n) : 0 ≤ used g i := by
    dsimp [used, integralFractional]
    split_ifs <;> norm_num
  have hmissed_le (g : Fin m) (i : Fin n) :
      missed g i ≤ (∑ h, ∑ j, missed h j) + ∑ h, ∑ j, used h j :=
    (entry_le_sum hmissed_nonneg g i).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun h _ =>
        Finset.sum_nonneg fun j _ => hused_nonneg h j))
  have hused_le (g : Fin m) (i : Fin n) :
      used g i ≤ (∑ h, ∑ j, missed h j) + ∑ h, ∑ j, used h j :=
    (entry_le_sum hused_nonneg g i).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun h _ =>
        Finset.sum_nonneg fun j _ => hmissed_nonneg h j))
  have hmandatory (i : Fin n) (g : Fin m) (hm : 1 - ε < x i g) : A g = i := by
    by_contra hne
    have hone : missed g i = 1 := by simp [missed, hm, hne, integralFractional]
    exact (not_lt_of_ge (hmissed_le g i)) (hone.symm ▸ hcost)
  have hallowed (g : Fin m) : ε ≤ x (A g) g := by
    apply le_of_not_gt
    intro hlow
    have hone : used g (A g) = 1 := by simp [used, hlow, integralFractional]
    exact (not_lt_of_ge (hused_le g (A g))) (hone.symm ▸ hcost)
  refine ⟨⟨hA, hmandatory, hallowed⟩, ?_⟩
  have hmissed_zero (g : Fin m) (i : Fin n) : missed g i = 0 := by
    by_cases hm : 1 - ε < x i g
    · simp [missed, hm, integralFractional, hmandatory i g hm]
    · simp [missed, hm]
  have hused_zero (g : Fin m) (i : Fin n) : used g i = 0 := by
    by_cases ha : A g = i
    · subst i
      simp [used, not_lt_of_ge (hallowed g)]
    · simp [used, integralFractional, ha]
  change (∑ g, ∑ i, missed g i) + (∑ g, ∑ i, used g i) = 0
  simp [hmissed_zero, hused_zero]

private theorem sum_weighted_entries {n m : ℕ} {α : Type*} [Fintype α]
    (p : α → ℝ) (f : Fin m → Fin n → α → ℝ) :
    (∑ a, p a * (∑ g, ∑ i, f g i a)) = ∑ g, ∑ i, ∑ a, p a * f g i a := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem roundingCost_eq_weighted_sum {n m : ℕ} {ε : ℝ} {x : Fin n → Fin m → ℝ}
    {α : Type*} [Fintype α] (p : α → ℝ) (A : α → Allocation n m)
    (hsum : ∑ a, p a = 1)
    (hmean : ∀ i g, ∑ a, p a * integralFractional (A a) i g = x i g) :
    (∑ a, p a * roundingCost ε x (integralFractional (A a))) = roundingCost ε x x := by
  classical
  unfold roundingCost
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [sum_weighted_entries, sum_weighted_entries]
  congr 1
  · apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hm : 1 - ε < x i g
    · simp only [ite_eq_left hm, mul_sub, mul_one, Finset.sum_sub_distrib, hsum, hmean]
    · simp [hm]
  · apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hl : x i g < ε
    · simpa only [ite_eq_left hl] using hmean i g
    · simp [hl]

theorem exists_zero_cost_of_decomposition {n m : ℕ} {ε : ℝ} {x : Fin n → Fin m → ℝ}
    {α : Type*} [Fintype α] (p : α → ℝ) (A : α → Allocation n m)
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (hmean : ∀ i g, ∑ a, p a * integralFractional (A a) i g = x i g)
    (hbalanced : ∀ a, 0 < p a → IsBalanced (A a))
    (hcost : roundingCost ε x x < 1) :
    ∃ a, 0 < p a ∧ IsAdmissibleRounding ε x (A a) ∧
      roundingCost ε x (integralFractional (A a)) = 0 := by
  have hex : ∃ a, 0 < p a ∧ roundingCost ε x (integralFractional (A a)) < 1 := by
    by_contra hnone
    have hle : (∑ a, p a) ≤ ∑ a, p a * roundingCost ε x (integralFractional (A a)) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : 0 < p a
      · have hge : 1 ≤ roundingCost ε x (integralFractional (A a)) :=
          le_of_not_gt (fun hlt => hnone ⟨a, ha, hlt⟩)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hge (hp a)
      · simp [le_antisymm (le_of_not_gt ha) (hp a)]
    rw [hsum, roundingCost_eq_weighted_sum p A hsum hmean] at hle
    exact (not_lt_of_ge hle) hcost
  obtain ⟨a, ha, hlt⟩ := hex
  exact ⟨a, ha, admissible_rounding_of_integral_cost_lt_one (hbalanced a ha) hlt⟩

/-- The manuscript's thresholds yield a zero-cost balanced rounding from any
finite convex decomposition of the overlap matrix into balanced allocations. -/
theorem exists_admissible_rounding_of_decomposition {n m : ℕ}
    {x : Fin n → Fin m → ℝ} (hx : IsBalancedFractional x)
    {α : Type*} [Fintype α] (p : α → ℝ) (A : α → Allocation n m)
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (hmean : ∀ i g, ∑ a, p a * integralFractional (A a) i g = x i g)
    (hbalanced : ∀ a, 0 < p a → IsBalanced (A a)) :
    ∃ a, 0 < p a ∧ IsAdmissibleRounding (roundingEpsilon n m) x (A a) ∧
      roundingCost (roundingEpsilon n m) x (integralFractional (A a)) = 0 :=
  exists_zero_cost_of_decomposition p A hp hsum hmean hbalanced
    (roundingCost_fractional_lt_one hx)

private theorem slot_column_indicator {n m : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (AssignmentSlot n m)) (i : Fin n) (g : Fin m) :
    (∑ offset : Fin (m / n) ⊕ Unit,
      σ.permMatrix ℝ (i, offset) (assignmentColumnEquiv n m hn (.inl g))) =
      integralFractional (slotPermAllocation hn σ) i g := by
  classical
  let column := assignmentColumnEquiv n m hn (.inl g)
  have hentry (offset : Fin (m / n) ⊕ Unit) :
      σ.permMatrix ℝ (i, offset) column =
        if (i, offset) = σ.symm column then 1 else 0 := by
    have hequiv : σ (i, offset) = column ↔ (i, offset) = σ.symm column := by
      constructor
      · intro h
        simpa using congrArg σ.symm h
      · intro h
        simpa using congrArg σ h
    have hmatrixEntry : σ.permMatrix ℝ (i, offset) column =
        if σ (i, offset) = column then 1 else 0 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
    simpa only [hequiv] using hmatrixEntry
  change (∑ offset : Fin (m / n) ⊕ Unit, σ.permMatrix ℝ (i, offset) column) =
    if (σ.symm column).1 = i then 1 else 0
  simp only [hentry]
  cases htarget : σ.symm column with
  | mk owner offset =>
    by_cases howner : owner = i
    · subst owner
      simp [Prod.mk.injEq]
    · simp [Prod.mk.injEq, howner, Ne.symm howner]

/-- Every feasible overlap matrix has a complete, balanced, zero-cost
admissible rounding at the manuscript's thresholds. -/
theorem exists_admissible_rounding {n m : ℕ} (hn : 0 < n)
    {x : Fin n → Fin m → ℝ} (hx : IsBalancedFractional x) :
    ∃ A : Allocation n m, IsAdmissibleRounding (roundingEpsilon n m) x A ∧
      roundingCost (roundingEpsilon n m) x (integralFractional A) = 0 := by
  classical
  obtain ⟨weights, hnonneg, hsum, hmatrix⟩ := exists_slot_perm_decomposition hn x hx
  have hmean (i : Fin n) (g : Fin m) :
      (∑ σ, weights σ * integralFractional (slotPermAllocation hn σ) i g) = x i g := by
    let column := assignmentColumnEquiv n m hn (.inl g)
    calc
      _ = ∑ σ, weights σ * (∑ offset : Fin (m / n) ⊕ Unit,
          σ.permMatrix ℝ (i, offset) column) := by
        simp only [column, slot_column_indicator]
      _ = ∑ offset : Fin (m / n) ⊕ Unit,
          ∑ σ, weights σ * σ.permMatrix ℝ (i, offset) column := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ offset : Fin (m / n) ⊕ Unit, squareExpandedMatrix hn x (i, offset) column := by
        apply Finset.sum_congr rfl
        intro offset _
        have hentry := congrArg
          (fun M : Matrix (AssignmentSlot n m) (AssignmentSlot n m) ℝ =>
            M (i, offset) column) hmatrix
        simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hentry
      _ = x i g := by
        simpa only [column, squareExpandedMatrix, Equiv.symm_apply_apply] using
          expanded_real_agent_sum x hx i g
  obtain ⟨σ, _, hA, hzero⟩ := exists_admissible_rounding_of_decomposition hx
    weights (slotPermAllocation hn) hnonneg hsum hmean (fun σ hpos =>
      slotPermAllocation_balanced hn σ
        (positive_weight_perm_respects_dummy hn x weights hnonneg hmatrix σ hpos))
  exact ⟨slotPermAllocation hn σ, hA, hzero⟩


end FairDivision.BF.Addendum
