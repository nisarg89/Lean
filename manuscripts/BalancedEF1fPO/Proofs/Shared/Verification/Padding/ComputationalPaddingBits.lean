import BalancedEF1fPO.Proofs.Shared.Verification.Padding.ComputationalPaddingData
import ArithmeticPrograms.Rational.RationalTableCostData
import BalancedEF1fPO.Proofs.Shared.Verification.Padding.ComputationalPaddingCore
import ArithmeticPrograms.Rational.RationalEncoding

/-!
# Rational data size of zero-valued padding

The computational statements use rational values in binary. This file
separates the elementary size calculation from the machine model: an entry
cost function assigns a natural-number bit cost to each rational value, and
the padded table copies every original entry plus exactly `n * dummyCount n m`
zero entries. The concrete binary format is supplied by `RationalEncoding`; proving that
writing the table takes polynomial machine time is a separate obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Rational zero padding is exactly the real-valued padding used by the
mathematical fairness and efficiency certificate after casting values. -/
theorem paddedRationalValue_cast {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n)
    (g : Fin (m + dummyCount n m)) :
    ((paddedRationalValue v i g : ℚ) : ℝ) =
      paddedValue (fun j h => ((v j h : ℚ) : ℝ)) i g := by
  induction g using Fin.addCases with
  | left g => simp [paddedRationalValue, paddedValue]
  | right g => simp [paddedRationalValue, paddedValue]

/-- The padded rational table has all original entries plus one zero entry
for each agent-dummy pair. This is an exact encoding-length identity for any
entrywise encoding cost. -/
theorem paddedRationalTableEntryCost_eq {n m : ℕ}
    (cost : ℚ → ℕ) (v : Fin n → Fin m → ℚ) :
    tableEntryCost cost (paddedRationalValue v) =
      tableEntryCost cost v + n * dummyCount n m * cost 0 := by
  classical
  simp only [tableEntryCost, paddedRationalValue, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Finset.sum_add_distrib]
  simp [nsmul_eq_mul]
  ring

/-- With the concrete rational encoding, padding adds exactly one encoded
zero entry per agent-dummy pair. -/
theorem paddedRationalSymbolCost_eq {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    tableEntryCost rationalEntrySymbolCost (paddedRationalValue v) =
      tableEntryCost rationalEntrySymbolCost v +
        n * dummyCount n m * rationalEntrySymbolCost 0 :=
  paddedRationalTableEntryCost_eq rationalEntrySymbolCost v

end FairDivision.FE
