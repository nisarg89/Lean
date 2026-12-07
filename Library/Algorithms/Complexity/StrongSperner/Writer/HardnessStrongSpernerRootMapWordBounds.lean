import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerRotatedReadyPipelineRAM
import Mathlib.Tactic

/-!
# A single polynomial word margin for the physical free/PURIFY root and copied input map

Every register and finite address required by the root descriptor writer
and input-map writer is bounded by one explicit product in the public
unary dimensions and paper copy count.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRootMapWordBounds

open StrongSpernerPhysicalRootBankRAM
open StrongSpernerRotatedReadyPipelineRAM

/-- The factor 100 covers all constant fields and the two nested
row/copy address calculations. -/
def rootMapWordBudget (N M q : ℕ) : ℕ :=
  100 * (N * M + 1) * (q + 1)

private theorem budget_major
    (N M q B : ℕ)
    (h : rootMapWordBudget N M q < B) :
    32 + 20 * (N * M) * (q + 1) + 20 * q < B := by
  dsimp [rootMapWordBudget] at h
  have hx : 1 ≤ N * M + 1 := by omega
  have hq : 1 ≤ q + 1 := by omega
  nlinarith

/-- One physical budget supplies the complete root writer contract. -/
theorem rootBankWordBounds_of_budget
    (N M q B : ℕ)
    (h : rootMapWordBudget N M q < B) :
    RootBankWordBounds N M q B := by
  have hMajor := budget_major N M q B h
  have hExpanded : 32 + 20 * (N * M) + 20 * ((N * M) * q) + 20 * q < B := by
    convert hMajor using 1 <;> ring
  refine {
    wordTwelve := by omega
    nm := by nlinarith
    qBound := by omega
    twiceNM := by nlinarith
    rootStart := by omega
    twiceQ := by omega
    baseWires := by
      rw [show (12 + N * M * 2) + (N * M) * (q * 2) =
        12 + 2 * (N * M) + 2 * ((N * M) * q) by ring]
      omega
    rootGates := by omega
    rows := ?_
    stages := ?_ }
  · intro u
    have hu : u.val ≤ N * M := by omega
    have hMul := Nat.mul_le_mul_left (q * 2) hu
    constructor <;> nlinarith
  · intro u t
    have hu : u.val ≤ N * M := by omega
    have ht : t.val ≤ q := by omega
    have hRow := Nat.mul_le_mul_left (q * 2) hu
    have hStep := Nat.mul_le_mul_left 2 ht
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The same margin covers every address in the copied-input table,
including the last copy's special second PURIFY port. -/
theorem inputMapWordBounds_of_budget
    (N M q B : ℕ)
    (hN : 0 < N) (hM : 0 < M)
    (hq : 0 < q)
    (h : rootMapWordBudget N M q < B) :
    InputMapWordBounds N M q B := by
  have hMajor := budget_major N M q B h
  have hNle : N ≤ N * M := by
    nlinarith
  have hMle : M ≤ N * M := by
    nlinarith
  refine {
    positive := hq
    wordTwelve := by omega
    n := by nlinarith
    m := by nlinarith
    qBound := by nlinarith
    nm := by nlinarith
    twiceNM := by nlinarith
    rootStart := by nlinarith
    twiceQ := by nlinarith
    lastPort := by omega
    copies := by nlinarith
    whole := by nlinarith
    cells := ?_ }
  intro copy unary
  have hc : copy.val ≤ q := by omega
  have hu : unary.val ≤ N * M := by omega
  have hCopy := Nat.mul_le_mul_left (N * M) hc
  have hRow := Nat.mul_le_mul_left (q * 2) hu
  have hPort :
      (if copy.val < q then 2 * copy.val
        else 2 * (q - 1) + 1) ≤ 2 * q + 1 := by
    split_ifs <;> omega
  have hLastPort : 2 * (q - 1) + 1 < B := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact hLastPort | nlinarith

/-- The margin is itself a polynomial in the public unary
parameters and the number of manuscript PURIFY stages. -/
theorem rootMapWordBudget_poly (N M q : ℕ) :
    rootMapWordBudget N M q ≤
      100 * (N + 1) * (M + 1) * (q + 1) := by
  dsimp [rootMapWordBudget]
  have hNM : N * M + 1 ≤ (N + 1) * (M + 1) := by
    nlinarith
  calc
    100 * (N * M + 1) * (q + 1) ≤
        100 * ((N + 1) * (M + 1)) * (q + 1) :=
      Nat.mul_le_mul_right (q + 1)
        (Nat.mul_le_mul_left 100 hNM)
    _ = 100 * (N + 1) * (M + 1) * (q + 1) := by ring

end StrongSpernerRootMapWordBounds
end FairDivision.FE.Hardness
