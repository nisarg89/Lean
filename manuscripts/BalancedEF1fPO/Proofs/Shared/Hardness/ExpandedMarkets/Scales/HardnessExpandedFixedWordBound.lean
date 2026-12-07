import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedFixedScaleRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceHeadersRAM
import Mathlib.Tactic

/-!
# One physical word bound for the fixed-gap copied-market reducer

A finite list records every scalar and intermediate value used by the
source parser, fixed-scale arithmetic, category scans, and public bit
writers. Taking one more than their sum gives all IMP+ guards at once.
The later runtime statement bounds the binary width of this selector.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Instance-independent arithmetic guards, polynomial in the source
population for each fixed rational gap. -/
def expandedFixedScalarGuardWords
    (ζ : ℚ) (n : ℕ) : List ℕ :=
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let C := expandedRationalCopyCoefficient ζ
  let E := expandedRationalReplicationE ζ
  let D := expandedRationalReplicationD ζ
  let k := expandedPolynomialCopyCount d T C n
  let A := expandedAgentCount n k T
  let Q := replicationCount A E D
  let M := A * Q
  let N := A * M
  [2, n, d, T, C, E, D,
    n + 1, (n + 1) * (n + 1),
    2 * T, 2 * T - 1, interpolationCount n T,
    C * (n + 1) ^ 2,
    C * (n + 1) ^ 2 + 2 * T +
      interpolationCount n T + 2,
    2 * k, 2 * k * n, A, A ^ 2, D * A ^ 2,
    1 + E, Q, n.size,
    2 * n.size + 1, 2 * (2 * n.size + 1),
    n * n, n * k, 2 * (n * k),
    universalGoodCount n k d,
    n * k + universalGoodCount n k d,
    M, N, 4 * T + 3, 8 * T + 3]

/-- The remaining guards arise from the literal input bitstream and
the two self-delimiting natural headers. -/
def expandedFixedInputGuardWords
    {n : ℕ} (u : Fin n → Fin n → ℚ) : List ℕ :=
  let bodyLength := (FairDivision.FE.rationalInstanceBits u).length
  let tableLength := (FairDivision.FE.rationalTableBits u).length
  [bodyLength, tableLength,
    2 ^ (Nat.size bodyLength + 1),
    2 ^ (Nat.size n + 1),
    2 ^ (tableLength + 1)]

/-- Every scalar and parser guard of the fixed public-word producer. -/
def expandedFixedGuardWords
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ) : List ℕ :=
  expandedFixedScalarGuardWords ζ n ++
    expandedFixedInputGuardWords u

/-- The selected word bound exceeds every recorded scalar guard. -/
def expandedFixedWordBound
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ) : ℕ :=
  1 + (expandedFixedGuardWords ζ u).sum

theorem expandedFixedMem_le_sum
    (xs : List ℕ) (x : ℕ) (hx : x ∈ xs) :
    x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp
      · simp only [List.sum_cons]
        have hle := ih hx
        omega

/-- Every guard in the finite list is strictly below the chosen word
bound, independently of which population or parser stage uses it. -/
theorem expandedFixedGuard_lt_bound
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ)
    (x : ℕ) (hx : x ∈ expandedFixedGuardWords ζ u) :
    x < expandedFixedWordBound ζ u := by
  unfold expandedFixedWordBound
  have h := expandedFixedMem_le_sum (expandedFixedGuardWords ζ u) x hx
  omega

/-- The selected bound has a genuine Boolean alphabet. -/
theorem expandedFixedWordBound_gt_two
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ) :
    2 < expandedFixedWordBound ζ u := by
  apply expandedFixedGuard_lt_bound ζ u
  simp [expandedFixedGuardWords,
    expandedFixedScalarGuardWords,
    expandedFixedInputGuardWords]

/-- Source-reader and physical-table guards follow from one choice. -/
theorem expandedFixedWordBound_guards
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ) :
    let d := expandedRationalDimension ζ
    let T := expandedRationalInterpolation ζ
    let C := expandedRationalCopyCoefficient ζ
    let E := expandedRationalReplicationE ζ
    let D := expandedRationalReplicationD ζ
    let k := expandedPolynomialCopyCount d T C n
    let A := expandedAgentCount n k T
    let Q := replicationCount A E D
    let M := A * Q
    let N := A * M
    let B := expandedFixedWordBound ζ u
    n < B ∧ d < B ∧ T < B ∧ C < B ∧
    E < B ∧ D < B ∧ n + 1 < B ∧
    (n + 1) * (n + 1) < B ∧
    2 * T < B ∧ 2 * T - 1 < B ∧
    interpolationCount n T < B ∧
    C * (n + 1) ^ 2 < B ∧
    C * (n + 1) ^ 2 + 2 * T +
      interpolationCount n T + 2 < B ∧
    k < B ∧ 2 * k * n < B ∧
    A < B ∧ A ^ 2 < B ∧ D * A ^ 2 < B ∧
    1 + E < B ∧ Q < B ∧
    (FairDivision.FE.rationalInstanceBits u).length < B ∧
    (FairDivision.FE.rationalTableBits u).length < B ∧
    n.size < B ∧ 2 * n.size + 1 < B ∧
    2 * (2 * n.size + 1) < B ∧
    n * n < B ∧
    2 ^ (Nat.size
      (FairDivision.FE.rationalInstanceBits u).length + 1) < B ∧
    2 ^ (Nat.size n + 1) < B ∧
    2 ^ ((FairDivision.FE.rationalTableBits u).length + 1) < B ∧
    n * k < B ∧ 2 * (n * k) < B ∧
    universalGoodCount n k d < B ∧
    n * k + universalGoodCount n k d < B ∧
    M < B ∧ N < B ∧ 4 * T + 3 < B ∧
    8 * T + 3 < B := by
  have hdoubleK : 2 * expandedPolynomialCopyCount
      (expandedRationalDimension ζ) (expandedRationalInterpolation ζ)
      (expandedRationalCopyCoefficient ζ) n < expandedFixedWordBound ζ u := by
    apply expandedFixedGuard_lt_bound ζ u
    simp only [expandedFixedGuardWords, expandedFixedScalarGuardWords,
      expandedFixedInputGuardWords, List.mem_append, List.mem_cons,
      List.not_mem_nil, eq_self_iff_true, true_or, or_true,
      false_or, or_false]
  have hk : expandedPolynomialCopyCount
      (expandedRationalDimension ζ) (expandedRationalInterpolation ζ)
      (expandedRationalCopyCoefficient ζ) n < expandedFixedWordBound ζ u := by
    omega
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact hk
    | apply expandedFixedGuard_lt_bound ζ u
      simp only [expandedFixedGuardWords, expandedFixedScalarGuardWords,
        expandedFixedInputGuardWords, List.mem_append, List.mem_cons,
        List.not_mem_nil, eq_self_iff_true, true_or, or_true,
        false_or, or_false]

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness.ExpandedFixedGapInitialRAM

open LiteralBitEmitterRAM ExpandedSourceHeadersRAM

/-- The enlarged physical bound includes the machine input length
cell; the reduction itself still runs at its selected source bound. -/
def physicalReductionWordBound
    (ζ : ℚ) {n : ℕ}
    (u : Fin n → Fin n → ℚ) : ℕ :=
  expandedFixedWordBound ζ u +
    (bitWords (framedSquareSourceBits u [])).length + 2

end FairDivision.FE.Hardness.ExpandedFixedGapInitialRAM
