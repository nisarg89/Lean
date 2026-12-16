import SantaClaus.Algorithm.BatchCapacity

/-! The first transfer of every small path contributes to its initiator.
The old recipients keep their prescribed fraction before rounding. -/
noncomputable section
namespace SantaClaus
open ExchangeTree Augment

variable {s : ExchangeInput} (a : ExchangeBatch s) {B : Alloc s.I} {t : ℕ}

def smallV (s : ExchangeInput) (i : Agent s) (g : Good s) : ℚ :=
  if 1 / loss s ≤ s.I.v i g then 0 else s.I.v i g

theorem smallV_nonneg (i : Agent s) (g : Good s) : 0 ≤ smallV s i g := by
  unfold smallV
  split;exact le_rfl;exact s.I.nonneg _ _

theorem ExchangeBatch.initiator (i : Agent s) (hi : i ∈ a.X) :
    1 / 32 ≤ ∑ g, a.extra i g * smallV s i g := by
  refine (a.value i hi).trans ?_
  simp only [extra,←List.sum_map_mul_right]
  rw [←SlotInput.sum_over_list a.F
    (fun p g => p.1 * trailShares s p.2.1 p.2.2 i g * smallV s i g)]
  refine List.sum_le_sum fun p hp => ?_
  obtain ⟨hw,_,_,g,gs,he,_,hs,_⟩ := a.valid p hp
  have hn (k : Good s) (_ : k ∈ Finset.univ) :
      0 ≤ p.1 * trailShares s p.2.1 p.2.2 i k * smallV s i k :=
    mul_nonneg (mul_nonneg hw.le (trailShares_nonneg _ _ _ _)) (smallV_nonneg _ _)
  by_cases hm : p.2.1 = i
  · refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ g))
    rw [hm] at hs
    rw [ite_eq_left hm,he,List.head?_cons,Option.elim,hm,smallV,loss,ite_eq_right (not_le.mpr hs)]
    apply mul_le_mul_of_nonneg_right _ (s.I.nonneg _ _)
    exact le_mul_of_one_le_right hw.le (trailShares_first _ _ _)
  · rw [ite_eq_right hm]
    exact Finset.sum_nonneg hn

theorem ExchangeBatch.new_row (h : Round s B t) (i : Agent s) (hi : i ∈ a.X) :
    roundFloor s.I.n s.h (t+1) ≤
      (∑ g, a.fraction B t i g * s.I.v i g) - 1 / loss s := by
  have hκ : 0 < (congestionSC s.I.n s.h : ℚ) := by exact_mod_cast congestion_pos _ _
  apply roundFloor_new (Nat.succ_pos _)
  have he : 1 / (128 * (congestionSC s.I.n s.h : ℚ) * (↑(t+1 : ℕ) : ℚ)) =
      exchangeScale s t * (1/32) := by
    rw [Nat.cast_succ,exchangeScale]
    field_simp
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (a.initiator i hi) (exchangeScale_pos s t).le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  by_cases hg : 1 / loss s ≤ s.I.v i g
  · rw [smallV,ite_eq_left hg,mul_zero,mul_zero]
    exact mul_nonneg ((a.fraction_valid h).1 i g) (s.I.nonneg _ _)
  · rw [smallV,ite_eq_right hg,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (s.I.nonneg _ _)
    unfold fraction raw shift
    rw [ite_eq_right (fun p => hg p.2)]
    have hm := a.main_nonneg i g
    have hu := (a.load_limit t g).1
    split <;> split <;> linarith [show 0 ≤ (t : ℚ) / (t+1) by positivity]

theorem ExchangeBatch.old_row (h : Round s B t) (i : Agent s) (hi : i ∈ Owners B) :
    roundFloor s.I.n s.h (t+1) ≤
      (∑ g, a.fraction B t i g * s.I.v i g) - 1 / loss s := by
  obtain ⟨ht,hu⟩ := h.value i hi
  refine (roundFloor_old ht hu).trans (sub_le_sub ?_ le_rfl)
  rw [util,Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  have hr := a.raw_nonneg t i g
  unfold fraction
  by_cases hg : B g = some i
  · rw [ite_eq_left hg,ite_eq_left hg]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by split; exact le_rfl;exact hr))
      (s.I.nonneg _ _)
  · rw [ite_eq_right hg,mul_zero,ite_eq_right hg,add_zero]
    exact mul_nonneg (by split;exact le_rfl;exact hr) (s.I.nonneg _ _)

end SantaClaus
