import Algorithms.SC.FractionalCycle

/-! Flow-neutral signed directions with at most one terminal of each sign. -/
noncomputable section
namespace SantaClaus

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {N : UnitNetwork V E}
  {D : ℤ} {x : E → ℤ} (C : FractionalCycle N D x)

def FractionalCycle.direction (e : E) : ℤ :=
  ∑ k ∈ C.steps, if C.arc k = e then C.sign k else 0

theorem FractionalCycle.direction_at {k : ℕ} (hk : k ∈ C.steps) :
    C.direction (C.arc k) = C.sign k := by
  unfold direction
  rw [Finset.sum_eq_single_of_mem k hk]
  · simp
  · intro l hl hne
    exact ite_eq_right (fun he => hne (C.arc_injective hl hk he))

theorem FractionalCycle.direction_support {e : E} (he : C.direction e ≠ 0) :
    ∃ k ∈ C.steps, C.arc k = e := by
  by_contra! h
  exact he (Finset.sum_eq_zero fun k hk => ite_eq_right (h k hk))

theorem FractionalCycle.conserved [Fintype E] (v : V) :
    N.net C.direction v = 0 := by
  let F (k : ℕ) : ℤ := if C.point k = v then 1 else 0
  unfold UnitNetwork.net direction
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k ∈ C.steps, (F (k+1) - F k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single_of_mem (C.arc k) (Finset.mem_univ _)]
      · simpa only [ite_true, F] using C.contribution k v
      · intro e _ he
        simp [Ne.symm he]
    _ = 0 := by
      rw [FractionalCycle.steps, Finset.sum_Ico_eq_sub _ C.nonempty.le,
        Finset.sum_range_sub F, Finset.sum_range_sub F]
      simp [F, C.close]

omit [DecidableEq E] in
theorem FractionalCycle.terminal_index {k l : ℕ} (hk : k ∈ C.steps) (hl : l ∈ C.steps)
    (h₁ : N.dst (C.arc k) = N.sink) (h₂ : N.dst (C.arc l) = N.sink)
    (hs : C.sign k = C.sign l) : k = l := by
  have hlt (a b : ℕ) (ha : a ∈ C.steps) (hb : b ∈ C.steps)
      (h₁ : N.dst (C.arc a) = N.sink) (h₂ : N.dst (C.arc b) = N.sink)
      (hh : C.sign a = C.sign b) (hab : a < b) : False := by
    have ha' := (Finset.mem_Ico.mp ha).1
    have hb' := (Finset.mem_Ico.mp hb).2
    rcases C.sink_sign a h₁ with ⟨h,he⟩|⟨h,he⟩ <;>
      rcases C.sink_sign b h₂ with ⟨h',he'⟩|⟨h',he'⟩
    · exact C.incoming_distinct C.close C.simple ha' hab hb' (he.trans he'.symm)
    · omega
    · omega
    · exact C.simple a b hab hb' (he.trans he'.symm)
  exact le_antisymm (Nat.le_of_not_gt (hlt l k hl hk h₂ h₁ hs.symm))
    (Nat.le_of_not_gt (hlt k l hk hl h₁ h₂ hs))

end SantaClaus
