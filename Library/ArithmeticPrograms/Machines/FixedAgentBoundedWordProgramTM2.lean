import ArithmeticPrograms.WordPrograms.RestrictedImpToTMPolytime
import ArithmeticPrograms.WordPrograms.FixedAgentOutputWordBound
import ArithmeticPrograms.Machines.FiniteTM2Polytime
import ArithmeticPrograms.RAM.RamLayoutBaseMonotonicity
import Lax109476Proofs.RamTransfer
import Lax759944Proofs.Encoding
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Polynomial transport for literal candidate-frame word programs

The candidate-frame routines copy input words and emit small structural
counts or tags. Once a concrete counted IMP+ Spec supplies correctness,
this lemma discharges the standard RAM/TM word-width and layout work
using the actual input's finite-alphabet length. Its hypotheses concern
only that concrete Spec, the explicit instruction polynomial, and a
bound on output words; no mathematical decision oracle is assumed.


-/

set_option autoImplicit false

namespace FairDivision.FE.BoundedWordProgramTM2

open FairDivision.FE
open Polynomial
open Lax808846Proofs.Imp Lax808846Proofs.Compile
open Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding
open Lax759944Proofs.RamToTM
open Lax218471.PolynomialTime
open Lax109476Proofs.RationalSizeBounds

/-- Sufficient base for literal input words, structural tags, and a
fixed natural parameter occurring in the finite program. -/
def base (fixed : ℕ) (input : List ℕ) : ℕ :=
  2 ^ (bitSize input + fixed + 20)

def layout (c : Com) : Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout c

noncomputable def wordPolynomial (c : Com) (fixed : ℕ) : Polynomial ℕ :=
  X + C (fixed + 21 +
    Lax109476Proofs.RamTransfer.layoutAllowance (layout c))

noncomputable def timePolynomial (c : Com)
    (instructions : Polynomial ℕ) : Polynomial ℕ :=
  C (layout c).const * instructions + 1

/-- All physical input words fit the source base, including its
length prefix. -/
theorem base_numeric (fixed : ℕ) (input : List ℕ) :
    3 < base fixed input ∧ fixed < base fixed input ∧
    input.length < base fixed input ∧
    (∀ u ∈ input, u < base fixed input) ∧
    fixed + 3 < base fixed input := by
  let L := bitSize input
  have hSmall (k : ℕ) (hk : Nat.size k ≤ L + fixed + 20) :
      k < base fixed input := by
    exact (Nat.lt_size_self k).trans_le
      (Nat.pow_le_pow_right (by decide) hk)
  have hLength := Lax759944Proofs.Encoding.length_le_bitSize input
  have hFixed := size_le_self fixed
  have hFixedAdd := size_add_le fixed 3
  have hThree := size_le_self 3
  refine ⟨hSmall 3 (by omega),
    hSmall fixed (by omega),
    hSmall input.length ((size_le_self _).trans (by omega)),
    ?_, hSmall (fixed + 3) ?_⟩
  · intro u hu
    exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  · omega

/-- The concrete counted Spec and instruction polynomial produce one
finite TM2 on the canonical input domain. Output words may be bounded by literal
input words or by the fixed structural bound `fixed+3`. -/
theorem finitePolytime_of_spec_outputBound
    {α β : Type}
    (ea : α → List ℕ) (eb : β → List ℕ) (f : α → β)
    (c : Com) (ext : α → String → ℕ) (fixed : ℕ)
    (K : α → ℕ) (instructions : Polynomial ℕ)
    (hSpec : ∀ (a : α) (B : ℕ),
      3 < B → fixed < B → (ea a).length < B →
      (∀ u ∈ ea a, u < B) →
      Spec B
        (fun σ => σ = initEnv (ext a) ((ea a).length :: ea a))
        c (fun _ τ => τ.out = eb (f a)) (K a))
    (hInstructions : ∀ a : α,
      K a ≤ instructions.eval (bitSize (ea a))) :
    FairDivision.Optimization.FiniteTM2.FinitePolytime (fun a => encode (ea a))
      (fun b => encode (eb b)) f := by
  apply restrictedImpSpec_to_finiteTuringPolytime
    ea eb f c ext (fun a => base fixed (ea a)) K
    (wordPolynomial c fixed) (timePolynomial c instructions)
  · intro a
    rcases base_numeric fixed (ea a) with
      ⟨h3, hFixed, hLength, hWords, _⟩
    exact hSpec a _ h3 hFixed hLength hWords
  · intro a u hu
    rcases base_numeric fixed (ea a) with
      ⟨_, _, hLength, hWords, _⟩
    rcases List.mem_cons.mp hu with h | h
    · simpa [h] using hLength
    · exact hWords u h
  · intro a
    let L := layout c
    let B := base fixed (ea a)
    let v := bitSize (ea a) + fixed + 21
    have hB : B < 2 ^ v := by
      have h := Nat.lt_size_self B
      simpa [B, base, v, Nat.size_pow] using h
    have hOne : 1 < B := by
      have h := (base_numeric fixed (ea a)).1
      omega
    have hEval : (wordPolynomial c fixed).eval (bitSize (ea a)) =
        v + Lax109476Proofs.RamTransfer.layoutAllowance L := by
      simp [wordPolynomial, v, L]
      omega
    have hWord : v + Lax109476Proofs.RamTransfer.layoutAllowance L ≤
        simulationWordWidth (wordPolynomial c fixed) (ea a) := by
      rw [← hEval]
      exact (polynomial_eval_le_simpleMajorant (wordPolynomial c fixed)
        (bitSize (ea a))).trans (by simp [simulationWordWidth])
    exact FairDivision.Optimization.RamLayoutBaseMonotonicity.fits_of_base_le_pow L B v _
      hOne (by dsimp [v]; omega) hB.le hWord
  · intro a u hu
    rcases base_numeric fixed (ea a) with
      ⟨h3, hFixed, hLength, hWords, _⟩
    obtain ⟨τ, hr, hOutputτ⟩ :=
      (hSpec a (base fixed (ea a)) h3 hFixed hLength hWords)
        (initEnv (ext a) ((ea a).length :: ea a)) rfl
    have hOutputBound : ∀ v ∈ eb (f a), v < base fixed (ea a) := by
      rw [← hOutputτ]
      exact FixedAgentOutputWordBound.output_bounded hr (by simp [initEnv])
    have huB : u < base fixed (ea a) := by
      rcases List.mem_append.mp hu with hInput | hOut
      · rcases List.mem_cons.mp hInput with h | h
        · simpa [h] using hLength
        · exact hWords u h
      · exact hOutputBound u hOut
    have hSize : Nat.size (base fixed (ea a)) =
        bitSize (ea a) + fixed + 21 := by
      simp [base, Nat.size_pow]
    have hWordEval : Nat.size (base fixed (ea a)) ≤
        (wordPolynomial c fixed).eval (bitSize (ea a)) := by
      rw [hSize]
      simp [wordPolynomial]
      omega
    exact huB.trans
      ((Nat.lt_size_self (base fixed (ea a))).trans_le
        (Nat.pow_le_pow_right (by decide) hWordEval))
  · intro a
    simp only [timePolynomial, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (hInstructions a)) 1


/-- Variant for a concrete input-selected source base. The actual
bounded Spec already supplies every computed output-word bound. -/
theorem finitePolytime_of_inputBaseSpec
    {α β : Type}
    (ea : α → List ℕ) (eb : β → List ℕ) (f : α → β)
    (c : Com) (ext : α → String → ℕ) (fixed : ℕ)
    (K : α → ℕ) (instructions : Polynomial ℕ)
    (hSpec : ∀ a : α,
      Spec (base fixed (ea a))
        (fun σ => σ = initEnv (ext a) ((ea a).length :: ea a))
        c (fun _ τ => τ.out = eb (f a)) (K a))
    (hInstructions : ∀ a : α,
      K a ≤ instructions.eval (bitSize (ea a))) :
    FairDivision.Optimization.FiniteTM2.FinitePolytime (fun a => encode (ea a))
      (fun b => encode (eb b)) f := by
  apply restrictedImpSpec_to_finiteTuringPolytime
    ea eb f c ext (fun a => base fixed (ea a)) K
    (wordPolynomial c fixed) (timePolynomial c instructions)
  · exact hSpec
  · intro a u hu
    rcases base_numeric fixed (ea a) with
      ⟨_, _, hLength, hWords, _⟩
    rcases List.mem_cons.mp hu with h | h
    · simpa [h] using hLength
    · exact hWords u h
  · intro a
    let L := layout c
    let B := base fixed (ea a)
    let v := bitSize (ea a) + fixed + 21
    have hB : B < 2 ^ v := by
      have h := Nat.lt_size_self B
      simpa [B, base, v, Nat.size_pow] using h
    have hOne : 1 < B := by
      have h := (base_numeric fixed (ea a)).1
      omega
    have hEval : (wordPolynomial c fixed).eval (bitSize (ea a)) =
        v + Lax109476Proofs.RamTransfer.layoutAllowance L := by
      simp [wordPolynomial, v, L]
      omega
    have hWord : v + Lax109476Proofs.RamTransfer.layoutAllowance L ≤
        simulationWordWidth (wordPolynomial c fixed) (ea a) := by
      rw [← hEval]
      exact (polynomial_eval_le_simpleMajorant (wordPolynomial c fixed)
        (bitSize (ea a))).trans (by simp [simulationWordWidth])
    exact FairDivision.Optimization.RamLayoutBaseMonotonicity.fits_of_base_le_pow L B v _
      hOne (by dsimp [v]; omega) hB.le hWord
  · intro a u hu
    rcases base_numeric fixed (ea a) with
      ⟨h3, hFixed, hLength, hWords, _⟩
    obtain ⟨τ, hr, hOutputτ⟩ :=
      (hSpec a) (initEnv (ext a) ((ea a).length :: ea a)) rfl
    have hOutputBound : ∀ v ∈ eb (f a), v < base fixed (ea a) := by
      rw [← hOutputτ]
      exact FixedAgentOutputWordBound.output_bounded hr (by simp [initEnv])
    have huB : u < base fixed (ea a) := by
      rcases List.mem_append.mp hu with hInput | hOut
      · rcases List.mem_cons.mp hInput with h | h
        · simpa [h] using hLength
        · exact hWords u h
      · exact hOutputBound u hOut
    have hSize : Nat.size (base fixed (ea a)) =
        bitSize (ea a) + fixed + 21 := by
      simp [base, Nat.size_pow]
    have hWordEval : Nat.size (base fixed (ea a)) ≤
        (wordPolynomial c fixed).eval (bitSize (ea a)) := by
      rw [hSize]
      simp [wordPolynomial]
      omega
    exact huB.trans
      ((Nat.lt_size_self (base fixed (ea a))).trans_le
        (Nat.pow_le_pow_right (by decide) hWordEval))
  · intro a
    simp only [timePolynomial, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (hInstructions a)) 1



/-- Backward-compatible interface; bounded execution itself supplies output fit. -/
theorem finitePolytime_of_spec
    {α β : Type}
    (ea : α → List ℕ) (eb : β → List ℕ) (f : α → β)
    (c : Com) (ext : α → String → ℕ) (fixed : ℕ)
    (K : α → ℕ) (instructions : Polynomial ℕ)
    (hSpec : ∀ (a : α) (B : ℕ),
      3 < B → fixed < B → (ea a).length < B →
      (∀ u ∈ ea a, u < B) →
      Spec B
        (fun σ => σ = initEnv (ext a) ((ea a).length :: ea a))
        c (fun _ τ => τ.out = eb (f a)) (K a))
    (hOutput : ∀ (a : α) (u : ℕ),
      u ∈ eb (f a) → (∃ v ∈ ea a, u ≤ v) ∨ u ≤ fixed + 3)
    (hInstructions : ∀ a : α,
      K a ≤ instructions.eval (bitSize (ea a))) :
    FairDivision.Optimization.FiniteTM2.FinitePolytime (fun a => encode (ea a))
      (fun b => encode (eb b)) f := by
  exact finitePolytime_of_spec_outputBound ea eb f c ext fixed K instructions
    hSpec hInstructions

/-- Forgetting the finite working alphabet witnesses recovers the original API. -/
theorem polytime_of_spec
    {α β : Type}
    (ea : α → List ℕ) (eb : β → List ℕ) (f : α → β)
    (c : Com) (ext : α → String → ℕ) (fixed : ℕ)
    (K : α → ℕ) (instructions : Polynomial ℕ)
    (hSpec : ∀ (a : α) (B : ℕ),
      3 < B → fixed < B → (ea a).length < B →
      (∀ u ∈ ea a, u < B) →
      Spec B
        (fun σ => σ = initEnv (ext a) ((ea a).length :: ea a))
        c (fun _ τ => τ.out = eb (f a)) (K a))
    (hOutput : ∀ (a : α) (u : ℕ),
      u ∈ eb (f a) → (∃ v ∈ ea a, u ≤ v) ∨ u ≤ fixed + 3)
    (hInstructions : ∀ a : α,
      K a ≤ instructions.eval (bitSize (ea a))) :
    Polytime (fun a => encode (ea a))
      (fun b => encode (eb b)) f := by
  exact (finitePolytime_of_spec ea eb f c ext fixed K instructions
    hSpec hOutput hInstructions).toPolytime

/-- Fixed affine arithmetic on an input word or the word-list length
has ample room in the common physical frame base. -/
theorem base_affine_numeric (fixed : ℕ) (input : List ℕ) :
    8 * (input.length + 1) + fixed + 8 < base fixed input ∧
      ∀ u ∈ input, 8 * (u + 1) + fixed + 8 < base fixed input := by
  let L := bitSize input
  have hSmall (x : ℕ) (hx : Nat.size x ≤ L + fixed + 20) :
      x < base fixed input :=
    (Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right (by decide) hx)
  have hAffine (u : ℕ) (hu : Nat.size u ≤ L) :
      8 * (u + 1) + fixed + 8 < base fixed input := by
    have hs := size_add_one_le u
    have hm := size_mul_le 8 (u + 1)
    have ha := size_add_le (8 * (u + 1)) fixed
    have hb := size_add_le (8 * (u + 1) + fixed) 8
    have hFixed := size_le_self fixed
    have hEight := size_le_self 8
    exact hSmall _ (by omega)
  refine ⟨hAffine input.length ((size_le_self _).trans
    (Lax759944Proofs.Encoding.length_le_bitSize input)), ?_⟩
  intro u hu
  have h := Lax759944Proofs.Encoding.bits_length_add_one_le_bitSize_of_mem hu
  apply hAffine u
  rw [Nat.size_eq_bits_len] at h
  omega

end FairDivision.FE.BoundedWordProgramTM2
