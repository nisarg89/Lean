import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalValueFreshRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedPolynomialCopyCount
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedRationalScales
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Finite polynomial source-to-expanded-rational-market producer

Fix d,T,C, and use the manuscript's explicit quadratic formula for k.
Only the source size and source table vary. The physical producer still
reads the literal n,k,T,d fields, while the typed input fixes their
canonical values. This gives the genuine polynomial output-size bound;
arbitrary exponentially large binary copy counts are not hidden in a
runtime assumption.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ExpandedRationalValueFreshTM2

open ExpandedRationalValueFreshRAM
open FairDivision.Optimization.FiniteTM2
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.RationalSizeBounds
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Polynomial

structure Source where
  n : ℕ
  positive : 0 < n
  u : Fin n → Fin n → ℚ
  promise : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1

def rawInput (d T C : ℕ) (hd : 0 < d) (hT : 0 < T) (a : Source) : Input where
  n := a.n
  k := expandedPolynomialCopyCount d T C a.n
  T := T
  d := d
  sourcePositive := a.positive
  copiesPositive := by
    unfold expandedPolynomialCopyCount
    exact Nat.mul_pos hd (by omega)
  interpolationPositive := hT
  u := a.u
  sourcePromise := a.promise

def inputWords (d T C : ℕ) (hd : 0 < d) (hT : 0 < T) (a : Source) :=
  words (rawInput d T C hd hT a)

def outputWords (d T C : ℕ) (hd : 0 < d) (hT : 0 < T) (a : Source) :=
  answer (rawInput d T C hd hT a)

noncomputable def copyPolynomial (d T C₀ : ℕ) : Polynomial ℕ :=
  C d * (C C₀ * (X + 1) ^ 2 + C (2 * T) * (X + 1) + 2)

noncomputable def agentPolynomial (d T C₀ : ℕ) : Polynomial ℕ :=
  2 * copyPolynomial d T C₀ * X + C (2 * T) * X

noncomputable def dimensionPolynomial (d T C₀ : ℕ) : Polynomial ℕ :=
  let K := copyPolynomial d T C₀
  let A := agentPolynomial d T C₀
  A * A + A + X * X + 5 * X * K + C (2 * T) * X +
    C (8 * T) + X + K + C d + 20

noncomputable def exponentPolynomial (d T C₀ : ℕ) := dimensionPolynomial d T C₀ + X + 100

noncomputable def instructionPolynomial (d T C₀ : ℕ) : Polynomial ℕ :=
  let A := agentPolynomial d T C₀
  (24 + ((C (36 * (2 : ℕ).size + 115)) * (X * X) + 24) + 2 +
    (11 * (X * X) + 6) + (38 * (X * X) + 6)) +
    (172 * (A * A) + 62) +
    (2 + C (ExpandedRationalValueWriterRAM.bodyCost T + 4) * (A * A) + 6)

noncomputable def base (d T C : ℕ) (hd : 0 < d) (hT : 0 < T) (a : Source) :=
  FairDivision.FE.PolynomialBaseProgramTM2.base (exponentPolynomial d T C)
    (inputWords d T C hd hT a)

/-- The literal source table bounds n and the explicit copy/agent polynomials. -/
theorem parameters (d T C : ℕ) (hd : 0 < d) (hT : 0 < T) (a : Source) :
    let L := bitSize (inputWords d T C hd hT a)
    let r := rawInput d T C hd hT a
    a.n ≤ L ∧ r.k ≤ (copyPolynomial d T C).eval L ∧
      agents r ≤ (agentPolynomial d T C).eval L ∧ (words r).length ≤ L := by
  dsimp
  let L := bitSize (inputWords d T C hd hT a)
  have hLength := Lax759944Proofs.Encoding.length_le_bitSize (inputWords d T C hd hT a)
  have hCount : (inputWords d T C hd hT a).length = 4 + 3 * (a.n * a.n) := by
    simp [inputWords, words, rawInput, Lax109476Proofs.WordDecoding.encodeRows_length] <;> ring
  have hn : a.n ≤ L := by
    have h := Nat.le_mul_self a.n
    dsimp [L] at *
    omega
  have hInterp := interpolationCount_le_twice a.n T
  have hk : expandedPolynomialCopyCount d T C a.n ≤ (copyPolynomial d T C).eval L := by
    simp only [copyPolynomial, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]
    unfold expandedPolynomialCopyCount
    apply Nat.mul_le_mul_left
    have hSquare : (a.n + 1) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  refine ⟨hn, hk, ?_, hLength⟩
  simp only [agents, rawInput, expandedAgentCount, agentPolynomial,
    eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) hn)
    (hInterp.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (2 * T) hn))

/-- Every address and literal numerator in the physical producer fits
one explicit polynomial-width exponential base. -/
theorem numeric (d T C : ℕ) (hd : 0 < d) (hT : 0 < T) (a : Source) :
    let r := rawInput d T C hd hT a
    let B := base d T C hd hT a
    4 < B ∧ WordBounds r B ∧ (words r).length < B ∧ (∀ u ∈ words r, u < B) := by
  dsimp
  let r := rawInput d T C hd hT a
  let L := bitSize (words r)
  let E := (exponentPolynomial d T C).eval L
  let D := (dimensionPolynomial d T C).eval L
  obtain ⟨hn, hk, hA, hLength⟩ := parameters d T C hd hT a
  have hnL : r.n ≤ L := hn
  have hkL : r.k ≤ (copyPolynomial d T C).eval L := hk
  have hAL : agents r ≤ (agentPolynomial d T C).eval L := hA
  have hLengthL : (words r).length ≤ L := hLength
  have hTL : r.T = T := rfl
  have hdL : r.d = d := rfl
  have hE : E = D + L + 100 := by simp [E, D, exponentPolynomial]
  have hSmall (z : ℕ) (hz : Nat.size z ≤ E) : z < base d T C hd hT a :=
    (Nat.lt_size_self z).trans_le (Nat.pow_le_pow_right (by decide) hz)
  have hBudget : agents r * agents r + agents r + r.n * r.n + r.n * r.k +
      2 * (r.n * r.k) + r.n * (2 * r.T - 1) +
      2 * (r.n * r.k) + 8 * r.T + r.n + r.k + r.d + 20 ≤ D := by
    simp only [D, dimensionPolynomial, eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
    rw [hTL, hdL]
    have hInterp : r.n * (2 * T - 1) ≤ (2 * T) * L := by
      have h := Nat.mul_le_mul hnL (Nat.sub_le (2 * T) 1)
      simpa only [Nat.mul_comm] using h
    have hA2 := Nat.mul_le_mul hAL hAL
    have hn2 := Nat.mul_le_mul hnL hnL
    have hnk := Nat.mul_le_mul hnL hkL
    simp only [Nat.mul_assoc] at hInterp ⊢
    omega
  have hLengthSize : (words r).length.size ≤ E := (size_le_self _).trans (by omega)
  refine ⟨hSmall 4 ((size_le_self 4).trans (by omega)), ?_, hSmall _ hLengthSize, ?_⟩
  · exact hSmall _ ((size_le_self _).trans (hBudget.trans (by omega)))
  · intro u hu
    have h := Lax109476Proofs.WordSolverSize.member_size_le hu
    exact hSmall u (by change u.size ≤ E; change u.size ≤ L at h; omega)

/-- All source classifications, full expanded-array scans, and rational
normalizations have the displayed genuine polynomial instruction bound. -/
theorem cost_le (d T C : ℕ) (hd : 0 < d) (hT : 0 < T) (a : Source) :
    programCost (rawInput d T C hd hT a) ≤
      (instructionPolynomial d T C).eval (bitSize (inputWords d T C hd hT a)) := by
  obtain ⟨hn, hk, hA, _⟩ := parameters d T C hd hT a
  simp only [programCost, sourceTagsCost, rawInput, instructionPolynomial,
    eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
  gcongr <;> assumption

/-- One actual finite-alphabet polynomial machine from the raw source
record at the manuscript's fixed positive dimension/interpolation scales. -/
theorem values_finiteTuringPolytime (d T C : ℕ) (hd : 0 < d) (hT : 0 < T) :
    FinitePolytime (fun a : Source => encode (inputWords d T C hd hT a)) encode
      (outputWords d T C hd hT) := by
  apply FairDivision.FE.PolynomialBaseProgramTM2.finitePolytime_of_spec
    (inputWords d T C hd hT) id (outputWords d T C hd hT) program
    (fun a => extent (rawInput d T C hd hT a))
    (exponentPolynomial d T C) (instructionPolynomial d T C)
    (fun a => programCost (rawInput d T C hd hT a))
  · intro a
    simp [exponentPolynomial] <;> omega
  · intro a
    rcases numeric d T C hd hT a with ⟨hB, hDim, hLength, hWords⟩
    exact from_initEnv (rawInput d T C hd hT a) _ hB hDim hLength hWords
  · intro a u hu
    rcases numeric d T C hd hT a with ⟨_, _, hLength, hWords⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hLength
    · exact hWords u hu
  · exact cost_le d T C hd hT

/-- Specialize exactly to the rational fixed-gap scales used by the
copied goods and chores answer interfaces. -/
theorem fixedGap_values_finiteTuringPolytime (ζ : ℚ) (hζ : 0 < ζ) :
    let d := expandedRationalDimension ζ
    let T := expandedRationalInterpolation ζ
    let C := expandedRationalCopyCoefficient ζ
    let hd := (expandedRationalDimension_spec hζ).1
    let hT := (expandedRationalInterpolation_spec hζ).2.2.2.1
    FinitePolytime (fun a : Source => encode (inputWords d T C hd hT a)) encode
      (outputWords d T C hd hT) := by
  exact values_finiteTuringPolytime _ _ _ _ _

@[simp] theorem outputWords_eq (d T C : ℕ) (hd : 0 < d) (hT : 0 < T) (a : Source) :
    outputWords d T C hd hT a =
      expandedAgentCount a.n (expandedPolynomialCopyCount d T C a.n) T ::
        Lax109476Proofs.WordDecoding.encodeRows
          (expandedSquareValueRatExplicit (k := expandedPolynomialCopyCount d T C a.n)
            (T := T) (d := d) a.u) := rfl

end FairDivision.FE.Hardness.ExpandedRationalValueFreshTM2
