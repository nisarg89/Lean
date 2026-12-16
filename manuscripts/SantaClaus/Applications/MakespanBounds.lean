import SantaClaus.Gap.AllocationTable
import SantaClaus.Gap.Charges

/-! Exact decisions on restricted schedules. The no optimum is strictly above
the threshold, so equality at the threshold is accepted. -/
noncomputable section
namespace SantaClaus

/-- The gate trees and private machines are produced together. The forced root job
makes the yes optimum exactly one. -/
def SchedGap (x : GapSource) (s : ScheduleInput) (A D : ℕ) : Prop :=
  twoTimes s ∧ 1 < D ∧ A ∣ D ∧
  (∀ j i p, s.duration j i = some p → p = 1 ∨ p = 1 / (D : ℚ)) ∧
  (gapYes x → (∃ a, eligible s a ∧ makespan s a = 1) ∧
    ∀ a, eligible s a → 1 ≤ makespan s a) ∧
  (¬ gapYes x → ∀ a, eligible s a → 2 - 1 / (A : ℚ) < makespan s a)

def schedTest (cost : ℚ) (A : ℕ) : Bool :=
  decide (cost.num * (A : ℤ) ≤ (2 * (A : ℤ) - 1) * cost.den)

theorem schedTest_iff (cost : ℚ) {A : ℕ} (ha : 0 < A) :
    schedTest cost A = true ↔ cost ≤ 2 - 1 / (A : ℚ) := by
  have hA : 0 < (A : ℚ) := by exact_mod_cast ha
  have hd : 0 < (cost.den : ℚ) := by exact_mod_cast cost.den_pos
  have h₂ : 2 - 1 / (A : ℚ) = (2 * A - 1) / (A : ℚ) := by
    field_simp
  rw [schedTest, decide_eq_true_iff, h₂]
  conv_rhs => lhs; rw [← cost.num_div_den]
  rw [div_le_div_iff₀ hd hA]
  norm_cast

-- uses: tableScheduleGap
theorem scheduleGapOutput (x : GapSource) (N : WideNet) (sep : N.separated)
    {A : ℕ} (ha : 0 < A) (hd : A ∣ N.D)
    (hy : gapYes x → opt N.instanceSC = 1)
    (hn : ¬gapYes x → opt N.instanceSC < 1 / (A : ℚ)) :
    SchedGap x N.splitNet.table A N.D := by
  obtain ⟨ht, hp, yes, no⟩ := tableScheduleGap N sep A ha
  exact ⟨ht, N.large, hd, hp, fun h => yes (hy h), fun h => no (hn h)⟩

-- uses: schedTest_iff
theorem schedTest_decides {x : GapSource} {s : ScheduleInput} {A D : ℕ}
    (gap : SchedGap x s A D) {ε : ℝ} (he : 0 < ε) (ha : 1 / ε ≤ A)
    (a : Schedule s) (ok : eligible s a)
    (alg : ∀ b, eligible s b → (makespan s a : ℝ) ≤ (2 - ε) * makespan s b) :
    schedTest (makespan s a) A = true ↔ gapYes x := by
  have hA : (0 : ℝ) < A := lt_of_lt_of_le (by positivity) ha
  have hε : 1 / (A : ℝ) ≤ ε := by
    rw [div_le_iff₀ hA, mul_comm]
    exact (div_le_iff₀ he).mp ha
  rw [schedTest_iff _ (by exact_mod_cast hA : 0 < A)]
  obtain ⟨_, _, _, _, hy, hn⟩ := gap
  constructor
  · intro ht
    by_contra h
    exact (hn h a ok).not_ge ht
  · intro h
    obtain ⟨⟨b, hb, hm⟩, _⟩ := hy h
    have happ := alg b hb
    rw [hm, Rat.cast_one, mul_one] at happ
    have ht := happ.trans (sub_le_sub_left hε 2)
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact ht

end SantaClaus
