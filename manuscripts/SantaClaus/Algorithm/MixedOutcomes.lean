import SantaClaus.Appendix.Capped

/-! Rounding mixed small and big rows with the sorted-slot lottery.
Every positive outcome is strictly within one cap of its mean. -/
noncomputable section
namespace SantaClaus

structure MixedOutcomes (s : SlotInput) (p : Mix s.I) : Prop where
  pos : 0 < s.T
  distribution : distributionSC s.I p
  marginal : ∀ i g, (p.map fun t => if t.2 g = some i then t.1 else 0).sum = s.x i g
  width : ∀ t ∈ p, ∀ u ∈ p, ∀ i, cappedUtility s.I s.T t.2 i ≤ cappedUtility s.I s.T u.2 i + s.T

variable {s : SlotInput} {p : Mix s.I}

theorem MixedOutcomes.support (h : MixedOutcomes s p) {t : ℚ × Alloc s.I} (ht : t ∈ p)
    (i : Fin s.I.n) (g : Fin s.I.m) (hg : t.2 g = some i) : 0 < s.x i g := by
  rw [← h.marginal]
  have hh := List.sum_lt_sum (l := p) (fun _ => (0 : ℚ))
    (fun a => if a.2 g = some i then a.1 else 0)
    (fun a ha => by split; exact (h.distribution.1 a ha).le; exact le_rfl)
    ⟨t,ht,by simpa [hg] using h.distribution.1 t ht⟩
  simpa using hh

theorem MixedOutcomes.strict_mean (h : MixedOutcomes s p)
    (t : ℚ × Alloc s.I) (ht : t ∈ p) (i : Fin s.I.n) :
    let M := ∑ g, s.x i g * min s.T (s.I.v i g)
    cappedUtility s.I s.T t.2 i < M + s.T ∧ M < cappedUtility s.I s.T t.2 i + s.T := by
  intro M
  let z (a : ℚ × Alloc s.I) := cappedUtility s.I s.T a.2 i
  have hh := h.distribution.1 t ht
  have hp : z t < z t + s.T := lt_add_of_pos_right _ h.pos
  have hL := List.sum_lt_sum (l := p)
    (fun a => a.1 * z t) (fun a => a.1 * (z a + s.T))
    (fun a ha => mul_le_mul_of_nonneg_left (h.width t ht a ha i) (h.distribution.1 a ha).le)
    ⟨t,ht,mul_lt_mul_of_pos_left hp hh⟩
  have hR := List.sum_lt_sum (l := p)
    (fun a => a.1 * z a) (fun a => a.1 * (z t + s.T))
    (fun a ha => mul_le_mul_of_nonneg_left (h.width a ha t ht i) (h.distribution.1 a ha).le)
    ⟨t,ht,mul_lt_mul_of_pos_left hp hh⟩
  have hm : (p.map fun a => a.1 * z a).sum = M :=
    Capped.mean_capped s.I s.T p s.x h.marginal i
  have hw : (p.map fun a => a.1).sum = 1 := h.distribution.2
  simp only [mul_add,List.sum_map_add,List.sum_map_mul_right,hm,hw,one_mul] at hL hR
  exact ⟨hL,hR⟩

theorem MixedOutcomes.small (h : MixedOutcomes s p) (i : Fin s.I.n)
    (hi : ∀ g, 0 < s.x i g → s.I.v i g < s.T)
    (t : ℚ × Alloc s.I) (ht : t ∈ p) :
    (∑ g, s.x i g * s.I.v i g) - s.T ≤ util s.I t.2 i := by
  have he : ∑ g, s.x i g * min s.T (s.I.v i g) = ∑ g, s.x i g * s.I.v i g := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rcases (s.feasible.1 i g).eq_or_lt with hg|hg
    · rw [← hg,zero_mul,zero_mul]
    · rw [min_eq_right (hi g hg).le]
  have hb := (h.strict_mean t ht i).2
  rw [he] at hb
  exact (sub_le_iff_le_add.mpr hb.le).trans (Capped.utility_dominates _ _ _ _)

end SantaClaus
