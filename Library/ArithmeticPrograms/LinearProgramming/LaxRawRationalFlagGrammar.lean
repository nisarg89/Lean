import ArithmeticPrograms.LinearProgramming.LaxReadSingletonRaw

/-!
# Exact success flag for one raw rational triple

The singleton reader's flag is one exactly when its incoming flag is one and
the pure rational parser accepts the same three physical words. This remains
true when the triple is valid but not reduced.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476Proofs.RamReadArray
open Lax109476Proofs.WordDecoding

theorem rawRational_flag_one_iff (xs : List ℕ)
    (v : ℕ) (hv : v ≤ 1) :
    flag xs v 1 = 1 ↔
      v = 1 ∧ ∃ q : ℚ,
        readRational xs = some (q, xs.drop 3) := by
  rw [LaxReadSingletonRaw.singleton_flag]
  cases h : readRational xs with
  | none =>
      simp [h]
  | some qr =>
      rcases qr with ⟨q, rest⟩
      have hdrop : xs.drop 3 = rest :=
        rational_drop xs q rest h
      simp [h, hdrop]

end FairDivision.Optimization
