import SantaClaus.Gap.ReadFields
import SantaClaus.Gap.SteinerReduction

/-! The timed unit-cost Steiner construction. -/
noncomputable section
namespace SantaClaus

/-- An unreachable terminal permits immediate rejection. Every emitted graph is feasible. -/
-- uses: steinerOfFields readsPadded
theorem steinerGap :
    ∃ (c C : ℝ) (P : Machine), 0 < c ∧ 0 < C ∧
      ∀ x : GapSource, GapValid x → x.d = 3 → x.K ^ 2 ≤ x.H →
      let time := (2 : ℝ) ^ (C * x.H)
      (¬gapYes x ∧ Runs P (gapBits x) [] time) ∨
      ∃ (g : DSTInput) (J r Λ : ℕ), SteinerGapOutput x g J r Λ c C ∧
        Runs P (gapBits x) (pack [dstBits g, natBits J, natBits r, natBits Λ]) time := by
  exact steinerOfFields (readsPadded true)

end SantaClaus
