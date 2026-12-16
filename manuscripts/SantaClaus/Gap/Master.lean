import SantaClaus.Gap.ReadFields
import SantaClaus.Gap.RawReduction

/-! The uniform master reduction. -/
noncomputable section
namespace SantaClaus

-- uses: allocationOfFields readsPadded
theorem gapConstruction :
    ∃ (c C : ℝ) (M : Machine), 0 < c ∧ 0 < C ∧
      ∀ x : GapSource, GapValid x → x.K ^ x.d ≤ x.H →
      ∃ (I : Inst) (A : ℕ), GapOutput x I A c C ∧
        Runs M (gapBits x) (pack [encode I, natBits A]) ((2 : ℝ) ^ (C * x.H)) := by
  exact allocationOfFields (readsPadded false)

end SantaClaus
