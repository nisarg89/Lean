import CutEvalTradeoff.Upper.Exact
import CutEvalTradeoff.Upper.Approximate
import CutEvalTradeoff.Lower.NearUniform
import CutEvalTradeoff.Lower.Evaluation
import CutEvalTradeoff.Similarity.Upper

/-! Deterministic theorem endpoints from the manuscript. -/

set_option autoImplicit false

namespace CutEvalTradeoff

/-- Theorem 1. -/
theorem exact_tradeoff : ExactTradeoff := Upper.exact_tradeoff

/-- Theorem 2, including its lower bound on evaluations. -/
theorem approximate_tradeoff : ApproximateTradeoff := by
  intro ε low high kind
  exact ⟨Upper.approximate_upper ε low high kind, approximate_lower kind ε low high⟩

/-- Theorem 3, including both regimes for similarity. -/
theorem similar_tradeoff : SimilarTradeoff := Similarity.similar_tradeoff

end CutEvalTradeoff
