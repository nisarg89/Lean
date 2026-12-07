import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerPointWord
import Mathlib.Data.Nat.Size

/-!
# Bit size of a fixed-size StrongSperner answer

The `2N` chosen witnesses have `N` coordinates each. Every coordinate
is below the grid side `M`, so its self-delimiting binary field uses at
most `2 * Nat.size M + 1` bits. Thus the answer has a direct quadratic
bound in the dimension and logarithmic dependence on the side length.
This is an output-size statement, distinct from the machine time needed
to find the witnesses.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Framed bit budget for one grid coordinate. -/
def strongSpernerCoordBitBudget (M : ℕ) : ℕ :=
  2 * Nat.size M + 1

/-- Every bounded coordinate fits the declared-side budget. -/
theorem strongSpernerCoordBits_length_le
    {M : ℕ} (v : Fin M) :
    (strongSpernerCoordBits v).length ≤
      strongSpernerCoordBitBudget M := by
  have hsize := Nat.size_le_size (Nat.le_of_lt v.isLt)
  simp only [strongSpernerCoordBits,
    FairDivision.FE.lengthPrefixedNatBits_length,
    strongSpernerCoordBitBudget]
  omega

/-- One point takes at most one coordinate budget per axis. -/
theorem strongSpernerPointBits_length_le
    (N M : ℕ) (point : Fin N → Fin M) :
    (strongSpernerPointBits M N point).length ≤
      N * strongSpernerCoordBitBudget M := by
  induction N with
  | zero => simp [strongSpernerPointBits]
  | succ N ih =>
      have hhead := strongSpernerCoordBits_length_le (point 0)
      have htail := ih (Fin.tail point)
      simp only [strongSpernerPointBits, List.length_append]
      calc
        (strongSpernerCoordBits (point 0)).length +
            (strongSpernerPointBits M N (Fin.tail point)).length ≤
          strongSpernerCoordBitBudget M +
            N * strongSpernerCoordBitBudget M :=
          Nat.add_le_add hhead htail
        _ = (N + 1) * strongSpernerCoordBitBudget M := by
          ring

/-- A fixed table of points is linear in its point count. -/
theorem strongSpernerPointTableBits_length_le
    (N M K : ℕ)
    (points : Fin K → Fin N → Fin M) :
    (strongSpernerPointTableBits N M K points).length ≤
      K * (N * strongSpernerCoordBitBudget M) := by
  induction K with
  | zero => simp [strongSpernerPointTableBits]
  | succ K ih =>
      have hhead := strongSpernerPointBits_length_le
        N M (points 0)
      have htail := ih (Fin.tail points)
      simp only [strongSpernerPointTableBits, List.length_append]
      calc
        (strongSpernerPointBits M N (points 0)).length +
            (strongSpernerPointTableBits N M K
              (Fin.tail points)).length ≤
          N * strongSpernerCoordBitBudget M +
            K * (N * strongSpernerCoordBitBudget M) :=
          Nat.add_le_add hhead htail
        _ = (K + 1) *
            (N * strongSpernerCoordBitBudget M) := by ring

/-- The exact `2N` sign-witness word has a quadratic-in-dimension
bit bound, with only binary width dependence on the grid side. -/
theorem strongSpernerTwoSignAnswerBits_length_le
    {N M : ℕ}
    (points : Fin (N + N) → Fin N → Fin M) :
    (strongSpernerTwoSignAnswerBits points).length ≤
      (N + N) * (N * strongSpernerCoordBitBudget M) := by
  exact strongSpernerPointTableBits_length_le
    N M (N + N) points

end FairDivision.FE.Hardness
