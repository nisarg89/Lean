import SantaClaus.Algorithm.MixedCount

/-! A maximum optional count on the positive lottery support reaches the
sum of optional fractional assignments. -/
noncomputable section
namespace SantaClaus

def optionalCount (I : Inst) (R : Finset (Fin I.n)) (a : Alloc I) : ℕ :=
  ∑ i, if i ∈ R then slotCount I a i else 0

variable {s : SlotInput} {p : Mix s.I}

theorem MixedOutcomes.count_mean (h : MixedOutcomes s p) (i : Fin s.I.n) :
    (p.map fun t => t.1 * (slotCount s.I t.2 i : ℚ)).sum = ∑ g, s.x i g := by
  have he (a : Alloc s.I) :
      (slotCount s.I a i : ℚ) = ∑ g, if a g = some i then (1 : ℚ) else 0 := by
    rw [Finset.sum_boole,slotCount]
  simp only [he,Finset.mul_sum]
  rw [SlotInput.sum_over_list]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [mul_ite,mul_one,mul_zero]
  exact h.marginal i g

theorem MixedOutcomes.optional_mean (h : MixedOutcomes s p) (R : Finset (Fin s.I.n)) :
    (p.map fun t => t.1 * (optionalCount s.I R t.2 : ℚ)).sum = ∑ i ∈ R, ∑ g, s.x i g := by
  have hv (a : Alloc s.I) : (optionalCount s.I R a : ℚ) =
      ∑ i, if i ∈ R then (slotCount s.I a i : ℚ) else 0 := by
    unfold optionalCount
    push_cast
    rfl
  simp only [hv, Finset.mul_sum]
  rw [SlotInput.sum_over_list]
  have he : Finset.univ.filter (fun i => i ∈ R) = R := by ext; simp
  conv_rhs => rw [← he, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ R
  · simpa only [hi, ite_true] using h.count_mean i
  · simp [hi]

theorem MixedOutcomes.best (h : MixedOutcomes s p) (R : Finset (Fin s.I.n))
    (t : ℚ × Alloc s.I) (hbest : ∀ u ∈ p, optionalCount s.I R u.2 ≤ optionalCount s.I R t.2) :
    (∑ i ∈ R, ∑ g, s.x i g) ≤ (optionalCount s.I R t.2 : ℚ) := by
  rw [← h.optional_mean R]
  have hh : ∀ u ∈ p, u.1 * (optionalCount s.I R u.2 : ℚ) ≤
      u.1 * (optionalCount s.I R t.2 : ℚ) := fun u hu =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast hbest u hu) (h.distribution.1 u hu).le
  refine (List.sum_le_sum hh).trans ?_
  rw [List.sum_map_mul_right]
  exact le_of_eq (by rw [show (p.map fun u => u.1).sum = 1 from h.distribution.2,one_mul])

theorem MixedOutcomes.optimal (h : MixedOutcomes s p) (R : Finset (Fin s.I.n)) :
    ∃ t ∈ p, ∀ u ∈ p, optionalCount s.I R u.2 ≤ optionalCount s.I R t.2 := by
  classical
  have hn : p ≠ [] := by
    intro he
    have hh := h.distribution.2
    simp [he] at hh
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil p hn
  obtain ⟨t,ht,hh⟩ := Finset.exists_max_image p.toFinset
    (fun a => optionalCount s.I R a.2) ⟨u,List.mem_toFinset.mpr hu⟩
  exact ⟨t,List.mem_toFinset.mp ht,fun v hv => hh v (List.mem_toFinset.mpr hv)⟩

end SantaClaus
