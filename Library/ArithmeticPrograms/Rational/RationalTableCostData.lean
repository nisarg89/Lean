import ArithmeticPrograms.Rational.RationalEncoding

/-! Pure entrywise costs of rational table files. These are the original
unchanged declarations; padding-specific size theorems import this core. -/

set_option autoImplicit false
namespace FairDivision.FE

/-- Sum of encoded entry lengths, excluding table delimiters and dimensions. -/
def tableEntryCost {n m : ℕ}
    (cost : ℚ → ℕ) (v : Fin n → Fin m → ℚ) : ℕ :=
  ∑ i : Fin n, ∑ g : Fin m, cost (v i g)

/-- Bits for one rational entry in the explicit self-delimiting code. -/
def rationalEntryBitCost (q : ℚ) : ℕ :=
  (rationalEntryBits q).length

/-- Bit cost of dimensions and the row-major valuation table. -/
def rationalInstanceBitCost {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : ℕ :=
  Nat.size n + Nat.size m + tableEntryCost rationalEntryBitCost v

theorem tableEntryCost_card_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    n * m ≤ tableEntryCost rationalEntryBitCost v := by
  classical
  unfold tableEntryCost
  calc
    n * m = ∑ _i : Fin n, ∑ _g : Fin m, (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin n, ∑ g : Fin m, rationalEntryBitCost (v i g) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro g _
      simp [rationalEntryBitCost, rationalEntryBits_length]

end FairDivision.FE
