import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLaxDecision
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScaleFEPolynomial
import Lax109476Proofs.RecoveryArithmeticBounds
import Lax109476Proofs.RationalArithmeticBounds
import Mathlib.Tactic

/-!
# Input size of the concrete FE Pareto LP query

Every coefficient is an original valuation, zero, or a unit sign.
The right-hand sides add at most `m` valuation entries per candidate
utility and at most `n` such utilities. The imported Lax height and
encoded-program size lemmas then give a displayed bound for the
actual solver input. This is a size theorem, not a costed producer.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram
open Lax109476.RationalEncoding
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.RationalArithmeticBounds

/-- Uniform height of all original rational valuation entries. -/
def rationalParetoSourceHeight {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : ℕ :=
  fixedAgentProductScaleM (rationalTableInputBits v)

/-- Height of one candidate's rational utility sum. -/
def rationalParetoCandidateHeight {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : ℕ :=
  (2 * rationalParetoSourceHeight v) ^ m

/-- Height of the total candidate utility over all agents. -/
def rationalParetoTotalHeight {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : ℕ :=
  (2 * rationalParetoCandidateHeight v) ^ n

/-- One cap for every matrix, bound, and objective rational. -/
def rationalParetoProgramHeight {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : ℕ :=
  rationalParetoSourceHeight v +
    rationalParetoCandidateHeight v +
    rationalParetoTotalHeight v + m + 3

theorem rationalPareto_input_entry_height
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (i : Fin n) (g : Fin m) :
    Height (v i g) (rationalParetoSourceHeight v) := by
  have h := fixedAgentFlatRational_height_le_inputBits
    v (rationalTableInputBits v) le_rfl
      (finProdFinEquiv (i, g))
  simpa [rationalParetoSourceHeight,
    fixedAgentFlatRationalValues] using h

theorem rationalPareto_candidate_height
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) (i : Fin n) :
    Height (rationalCandidateValue v A i)
      (rationalParetoCandidateHeight v) := by
  have hsum := height_sum (bundle A i) (v i)
    (rationalParetoSourceHeight v)
    (fun g _ => rationalPareto_input_entry_height v i g)
  have hcard : (bundle A i).card ≤ m := by
    calc
      (bundle A i).card ≤
          (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
  have hSourcePos : 0 < rationalParetoSourceHeight v := by
    unfold rationalParetoSourceHeight fixedAgentProductScaleM
    positivity
  have hpow :
      (2 * rationalParetoSourceHeight v) ^
        (bundle A i).card ≤
      rationalParetoCandidateHeight v := by
    exact Nat.pow_le_pow_right (by omega) hcard
  exact height_mono _ (by
    simpa [rationalCandidateValue] using hsum) hpow

theorem rationalPareto_total_height
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) :
    Height (∑ i : Fin n, rationalCandidateValue v A i)
      (rationalParetoTotalHeight v) := by
  have hsum := height_sum (Finset.univ : Finset (Fin n))
    (rationalCandidateValue v A)
    (rationalParetoCandidateHeight v)
    (fun i _ => rationalPareto_candidate_height v A i)
  simpa [rationalParetoTotalHeight] using hsum

/-- The concrete program's actual entries all fit the same rational
height cap, independent of the candidate's combinatorial shape. -/
theorem rationalParetoLaxProgram_height
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) :
    let P := rationalParetoLaxProgram v A
    let H := rationalParetoProgramHeight v
    (∀ i j, Height (P.A i j) H) ∧
      (∀ i, Height (P.b i) H) ∧
      (∀ j, Height (P.c j) H) := by
  dsimp
  let H := rationalParetoProgramHeight v
  have hOne : 1 ≤ H := by
    dsimp [H, rationalParetoProgramHeight]
    omega
  have hSource : rationalParetoSourceHeight v ≤ H := by
    dsimp [H, rationalParetoProgramHeight]
    omega
  have hCandidate : rationalParetoCandidateHeight v ≤ H := by
    dsimp [H, rationalParetoProgramHeight]
    omega
  have hTotal : rationalParetoTotalHeight v ≤ H := by
    dsimp [H, rationalParetoProgramHeight]
    omega
  have hm : m + 1 ≤ H := by
    dsimp [H, rationalParetoProgramHeight]
    omega
  have hZero : Height 0 H :=
    height_mono 0 height_zero hOne
  have hUnit : Height (1 : ℚ) H :=
    height_nat 1 H hOne hOne
  have hNegUnit : Height (-1 : ℚ) H :=
    height_neg 1 H hUnit
  have hEntry (i : Fin n) (g : Fin m) :
      Height (v i g) H :=
    height_mono _ (rationalPareto_input_entry_height v i g)
      hSource
  have hRhs (row : RationalParetoRow n m) :
      Height (rationalParetoRhs v A row) H := by
    rcases row with ⟨g, upper⟩ | ⟨i, upper⟩ | i | ⟨⟩
    · cases upper with
      | false => simpa [rationalParetoRhs] using hUnit
      | true => simpa [rationalParetoRhs] using hNegUnit
    · have hQ :
          Height (((m / n + 1 : ℕ) : ℚ)) H := by
        apply height_nat
        · exact (Nat.add_le_add_right (Nat.div_le_self m n) 1).trans hm
        · exact hOne
      have hQ0 : Height (((m / n : ℕ) : ℚ)) H := by
        apply height_nat
        · exact (Nat.div_le_self m n).trans (by omega)
        · exact hOne
      cases upper
      · simpa [rationalParetoRhs] using hQ0
      · simpa [rationalParetoRhs, Nat.cast_add] using
          height_neg _ H hQ
    · exact height_mono _
        (rationalPareto_candidate_height v A i) hCandidate
    · exact height_mono _
        (rationalPareto_total_height v A) hTotal
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change Height
      (-rationalParetoBoxMatrix v
        ((rationalParetoBoxRowCode n m).symm i)
        ((rationalParetoColumnCode n m).symm j)) H
    apply height_neg
    rcases (rationalParetoBoxRowCode n m).symm i with
      row | upper
    · rcases row with ⟨g, sign⟩ | ⟨k, sign⟩ | k | ⟨⟩
      · rcases (rationalParetoColumnCode n m).symm j with
          ⟨agent, item⟩ | ⟨⟩
        · simp [rationalParetoBoxMatrix,
            rationalParetoMatrix] <;>
            split_ifs <;>
            first | exact hZero | exact hUnit | exact hNegUnit
        · simpa [rationalParetoBoxMatrix,
            rationalParetoMatrix] using hZero
      · rcases (rationalParetoColumnCode n m).symm j with
          ⟨agent, item⟩ | ⟨⟩
        · simp [rationalParetoBoxMatrix,
            rationalParetoMatrix] <;>
            split_ifs <;>
            first | exact hZero | exact hUnit | exact hNegUnit
        · simpa [rationalParetoBoxMatrix,
            rationalParetoMatrix] using hZero
      · rcases (rationalParetoColumnCode n m).symm j with
          ⟨agent, item⟩ | ⟨⟩
        · simp [rationalParetoBoxMatrix,
            rationalParetoMatrix] <;>
            split_ifs <;>
            first | exact hZero | exact hEntry k item
        · simpa [rationalParetoBoxMatrix,
            rationalParetoMatrix] using hZero
      · rcases (rationalParetoColumnCode n m).symm j with
          ⟨agent, item⟩ | ⟨⟩
        · simpa [rationalParetoBoxMatrix,
            rationalParetoMatrix] using hEntry agent item
        · simpa [rationalParetoBoxMatrix,
            rationalParetoMatrix] using hNegUnit
    · by_cases hcol : (rationalParetoColumnCode n m).symm j = upper
      · simpa [rationalParetoBoxMatrix, hcol] using hNegUnit
      · simpa [rationalParetoBoxMatrix, hcol] using hZero
  · intro i
    change Height
      (-rationalParetoBoxRhs v A
        ((rationalParetoBoxRowCode n m).symm i)) H
    apply height_neg
    cases (rationalParetoBoxRowCode n m).symm i with
    | inl row => exact hRhs row
    | inr _ => exact hNegUnit
  · intro j
    change Height
      (-rationalParetoNegMarginCost
        ((rationalParetoColumnCode n m).symm j)) H
    apply height_neg
    cases (rationalParetoColumnCode n m).symm j with
    | inl _ => exact hZero
    | inr _ => exact hNegUnit

/-- A displayed encoded-input bound for the exact Lax solver call. -/
theorem rationalParetoLaxProgram_bitSize_le
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) :
    bitSize (encodeProgram (rationalParetoLaxProgram v A)) ≤
      let R := (m * 2 + (n * 2 + (n + 1))) + (n * m + 1)
      let S := n * m + 1
      R + S + 2 + (R * S + R + S) *
        (4 + 2 * Nat.size (rationalParetoProgramHeight v)) := by
  obtain ⟨hA, hb, hc⟩ := rationalParetoLaxProgram_height v A
  exact Lax109476Proofs.RecoveryArithmeticBounds.program_height_size
    (rationalParetoLaxProgram v A)
    (rationalParetoProgramHeight v) hA hb hc

end FairDivision.FE
