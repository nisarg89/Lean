import CutEvalTradeoff.Deterministic
import CutEvalTradeoff.Upper.Randomized

/-! The five theorem endpoints certified for the manuscript. -/

set_option autoImplicit false

namespace CutEvalTradeoff

/-- Theorem 5. -/
theorem randomized_budget : RandomizedBudget := Upper.randomized_budget

end CutEvalTradeoff
