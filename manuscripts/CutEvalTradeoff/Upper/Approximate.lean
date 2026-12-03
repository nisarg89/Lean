import CutEvalTradeoff.Upper.ApproximateCake
import CutEvalTradeoff.Upper.BurntProgram

/-! Connected approximate cake allocation by admission, and burnt cake by routing. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper

open FairDivision.Cake MeasureTheory Set

/-- Group admission and reserved-agent routing are separate protocols. -/
def approximateController (n : ℕ) (kind : Kind) (ε : ℝ) : DetProtocol n :=
  match kind with
  | .cake => IntervalProgram.compile (approximateCakeProgram n ⌈1 / ε⌉₊ ε) []
  | .burntCake => IntervalProgram.compile (approximateBurntProgram n (max 2 ⌈128 / ε⌉₊) ε) []

theorem approximate_upper (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (kind : Kind) :
    ApproximateUpper kind ε := by
  cases kind
  · exact approximate_cake_upper ε hε hε'
  · exact approximate_burnt_upper ε hε hε'

end CutEvalTradeoff.Upper
