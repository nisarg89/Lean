import SantaClaus.Algorithm.MixedOutcomes

/-! Integral big counts from the width and the exact positive marginals. -/
noncomputable section
namespace SantaClaus

def slotCount (I : Inst) (a : Alloc I) (i : Fin I.n) : ℕ :=
  (Finset.univ.filter fun g => a g = some i).card

variable {s : SlotInput} {p : Mix s.I}

theorem MixedOutcomes.big (h : MixedOutcomes s p) (i : Fin s.I.n)
    (hi : ∀ g, 0 < s.x i g → s.T ≤ s.I.v i g)
    (hm : ∑ g, s.x i g ≤ 1) (t : ℚ × Alloc s.I) (ht : t ∈ p) :
    slotCount s.I t.2 i ≤ 1 ∧ ((∑ g, s.x i g) = 1 → slotCount s.I t.2 i = 1) := by
  have hz : cappedUtility s.I s.T t.2 i = (slotCount s.I t.2 i : ℚ) * s.T := by
    unfold cappedUtility slotCount
    rw [← Finset.sum_boole,Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : t.2 g = some i
    · simp [hg,min_eq_left (hi g (h.support ht i g hg))]
    · simp [hg]
  have hm' : ∑ g, s.x i g * min s.T (s.I.v i g) = (∑ g, s.x i g) * s.T := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rcases (s.feasible.1 i g).eq_or_lt with hg|hg
    · rw [← hg, zero_mul, zero_mul]
    · rw [min_eq_left (hi g hg)]
  have hv := h.strict_mean t ht i
  dsimp only at hv
  rw [hz,hm'] at hv
  have hl : (slotCount s.I t.2 i : ℚ) < 2 := by
    apply (mul_lt_mul_iff_left₀ h.pos).mp
    linarith [mul_le_mul_of_nonneg_right hm h.pos.le]
  have hlt : slotCount s.I t.2 i < 2 := by exact_mod_cast hl
  refine ⟨by omega,fun hs => ?_⟩
  rw [hs,one_mul] at hv
  have hp : 0 < slotCount s.I t.2 i := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero,zero_mul] at hv
    linarith
  omega

theorem slotCount_one {I : Inst} {a : Alloc I} {i : Fin I.n} :
    slotCount I a i = 1 ↔ ∃! g, a g = some i := by
  rw [slotCount,Finset.card_eq_one]
  constructor
  · rintro ⟨g,hg⟩
    have he (v : Fin I.m) : a v = some i ↔ v = g := by
      have hv := Finset.ext_iff.mp hg v
      simpa using hv
    exact ⟨g,(he g).mpr rfl,fun v h => (he v).mp h⟩
  · rintro ⟨g,hg,hu⟩
    refine ⟨g,?_⟩
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨hu v,fun hv => by rw [hv]; exact hg⟩

end SantaClaus
