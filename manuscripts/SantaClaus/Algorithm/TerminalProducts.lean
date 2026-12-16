import SantaClaus.Algorithm.Swap

/-! Factoring out the two changing terminal probabilities from a product. -/
noncomputable section
namespace SantaClaus
variable {E : Type*}

theorem keep_prod_nonneg (s : Finset E) (p : E → ℝ) (a : E → DualNumber ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (ha : ∀ i ∈ s, 1 ≤ (a i).fst ∧ 0 ≤ (a i).snd) :
    1 ≤ (∏ i ∈ s, keepMoment (p i) (a i)).fst ∧
    0 ≤ (∏ i ∈ s, keepMoment (p i) (a i)).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hpi := hp i (Finset.mem_insert_self _ _)
    obtain ⟨h₁,h₂⟩ := ha i (Finset.mem_insert_self _ _)
    obtain ⟨hf,hz⟩ := ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have hf' : 1 ≤ (keepMoment (p i) (a i)).fst :=
      le_add_of_nonneg_right (mul_nonneg hpi (sub_nonneg.mpr h₁))
    have hz' : 0 ≤ (keepMoment (p i) (a i)).snd := mul_nonneg hpi h₂
    rw [Finset.prod_insert hi, TrivSqZeroExt.fst_mul, DualNumber.snd_mul]
    exact ⟨one_le_mul_of_one_le_of_one_le hf' hf,
      add_nonneg (mul_nonneg (zero_le_one.trans hf') hz)
        (mul_nonneg hz' (zero_le_one.trans hf))⟩

theorem swap_prod_split [DecidableEq E] (s : Finset E) (p δ : E → ℝ)
    (a : E → DualNumber ℝ) {i j : E} (hne : i ≠ j) (hi : i ∈ s) (hj : j ∈ s)
    (h₁ : δ i = 1) (h₂ : δ j = -1)
    (h₀ : ∀ k ∈ s, k ≠ i → k ≠ j → δ k = 0) (t : ℝ) :
    (∏ k ∈ s, keepMoment (p k + t * δ k) (a k)) =
      swapMark (a i) (a j) (∏ k ∈ (s.erase i).erase j, keepMoment (p k) (a k))
        (p i) (p j) t := by
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hne.symm,hj⟩
  rw [← Finset.mul_prod_erase s _ hi, ← Finset.mul_prod_erase (s.erase i) _ hj',
    h₁, h₂, mul_one, mul_neg_one, ← sub_eq_add_neg, ← mul_assoc]
  unfold swapMark
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨hkj,hk⟩ := Finset.mem_erase.mp hk
  obtain ⟨hki,hk⟩ := Finset.mem_erase.mp hk
  rw [h₀ k hk hki hkj, mul_zero, add_zero]

end SantaClaus
