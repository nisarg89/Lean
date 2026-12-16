import SantaClaus.Gap.ReadFields
import SantaClaus.Gap.RawReduction

/-! Timed reduction to a schedule with exactly two finite processing times. -/
noncomputable section
namespace SantaClaus

-- uses: schedulingOfFields readsPadded
theorem makespanGap :
    ∃ (c C : ℝ) (P : Machine), 0 < c ∧ 0 < C ∧
      ∀ x : GapSource, GapValid x → x.d = 3 → x.K ^ 3 ≤ x.H →
      ∃ (s : ScheduleInput) (A D : ℕ), SchedGap x s A D ∧
        (2 : ℝ) ^ (c * x.H / (x.K : ℝ) ^ 3) ≤ A ∧
        Runs P (gapBits x) (pack [schedBits s, natBits A]) ((2 : ℝ) ^ (C * x.H)) := by
  exact schedulingOfFields (readsPadded false)

end SantaClaus
