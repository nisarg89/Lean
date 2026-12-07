import ArithmeticPrograms.Rational.RationalWordFoldFP

/-! The additive specialization of the shared binary rational sequence evaluator. -/
set_option autoImplicit false
namespace FairDivision.Optimization.RationalWordSumFP
open Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
abbrev W := List Bool
noncomputable def sum (k : W → ℕ) (entry : W → W) := RationalWordFoldFP.fold false k entry
theorem sum_fp {k : W→ℕ} {entry : W→W} (hk : UnaryFn k) (he : entry∈FP) : sum k entry∈FP :=
  RationalWordFoldFP.fold_fp false hk he
theorem sum_exact {k : W → ℕ} {entry : W → W} (z : W) (a : ℕ → ℚ)
    (h : ∀ i, i < k z → entry (child z i)=rat (a i)) :
    sum k entry z=rat (∑ i ∈ Finset.range (k z), a i) :=
  RationalWordFoldFP.fold_exact false z a h
end FairDivision.Optimization.RationalWordSumFP
