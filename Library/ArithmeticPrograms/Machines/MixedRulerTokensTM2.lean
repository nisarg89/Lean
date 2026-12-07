import ArithmeticPrograms.LinearProgramming.MixedRulerTokensRAM
import FairDivision.Computation.Optimization.Convexity.MixedRulerCommandEnvelope
import ArithmeticPrograms.Machines.UnaryTokenReservoirTM2
import FairDivision.Computation.Optimization.Convexity.FinitePointwiseComposition

/-!
# Actual mixed-ruler token and reservoir computers

The producer's degree-two word polynomial is fixed independently of the
agent exponent A. Its actual instruction count, including the W literal
zero writes, is preserved by the pointwise simulator. The binary reservoir
then comes from the fixed linear finite-state codec, rather than a wide-word
RAM shift. All numerical exponents in the resulting bit-time bound are
absolute; dimensions occur in the explicit scalar parameters and W.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 50000

namespace FairDivision.Optimization.MixedRulerTokensTM2

open MixedRulerTokensRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Compile Lax759944.BinaryWordEncoding
open Lax759944Proofs.RamToTM Polynomial FinitePointwiseRuntime

noncomputable def wordPolynomial (index C A d : ℕ) : Polynomial ℕ :=
  exponent index C A d + Polynomial.C
    (Lax109476Proofs.RamTransfer.layoutAllowance
      (ImpPointwiseRuntime.autoLayout (program index C A d)))

noncomputable def tokenTime (index C A d : ℕ) (a : Input index) : ℕ :=
  ImpPointwiseRuntime.time (program index C A d)
    (ImpPointwiseRuntime.autoLayout (program index C A d))
    (wordPolynomial index C A d) a.1 (cost index C A d a)

/-- Concrete token producer: no runtime, arithmetic, parser, or layout
premise remains. In particular A is a literal loop bound, not a degree in
this machine's allocated word width. -/
noncomputable def computer (index C A d : ℕ) : Computer
    (fun a : Input index => encode a.1) encode (outputWords C A d)
    (tokenTime index C A d) := by
  apply ImpPointwiseRuntime.of_spec (fun a : Input index => a.1)
    (outputWords C A d) (program index C A d) (base index C A d)
    (cost index C A d) extent (wordPolynomial index C A d)
  · intro a u hu
    obtain ⟨h3, hLen, hL, hConstants, hW, hWords⟩ := resources index C A d a
    exact (List.mem_cons.mp hu).elim (fun h => h ▸ hLen) (hWords u)
  · exact program_spec index C A d
  · intro a w hw
    apply Lax109476Proofs.RamTransfer.layout_fits
    · simp [exponent, length]
    · simpa only [wordPolynomial, eval_add, eval_C, length] using hw
  · intro a u hu
    obtain ⟨h3, hLen, hL, hConstants, hW, hWords⟩ := resources index C A d a
    have hUnder : u < base index C A d a := by
      rcases List.mem_append.mp hu with hInput | hOutput
      · exact (List.mem_cons.mp hInput).elim (fun h => h ▸ hLen) (hWords u)
      · simp only [outputWords, List.mem_replicate] at hOutput
        rcases hOutput with ⟨_, rfl⟩
        omega
    exact hUnder.trans_le (Nat.pow_le_pow_right (by decide) (by
      simp only [base, wordPolynomial, eval_add,eval_C,length]; omega))

/-- A single concrete reservoir producer, chosen before its canonical
input. The wide value is represented only by its output digits. -/
noncomputable def reservoirComputer (index C A d : ℕ) : Computer
    (fun a : Input index => encode a.1) encode
    (fun a => [2 ^ ruler C A d a])
    (fun a => tokenTime index C A d a + 5 * ruler C A d a + 7) := by
  let token : Computer (fun a : Input index => encode a.1)
      (fun W : ℕ => encode (List.replicate W 0)) (ruler C A d)
      (tokenTime index C A d) :=
    (computer index C A d).changeOutput (fun _ => rfl)
  let codec := UnaryTokenReservoirTM2.computer
  let composed := FinitePointwiseRuntime.compose token codec
  apply composed.weaken
  intro a
  simp [token, UnaryTokenReservoirTM2.encode_zero_tokens]
  omega

/-- All syntactic source constants and allocated-width coefficients are
charged to this numerical scalar. Its exponent below is absolute. -/
def parameter (index C A d : ℕ) := C + A + d + index + MixedRulerTokensRAM.syntaxWeight + 100

private theorem degree_le (index C A d : ℕ) :
    ((wordPolynomial index C A d) + Polynomial.C 7).natDegree ≤ 2 := by
  have hX : ((X : Polynomial ℕ) + 1).natDegree ≤ 1 := by
    exact (natDegree_add_le _ _).trans (by simp)
  have hPow : (((X : Polynomial ℕ) + 1) ^ 2).natDegree ≤ 2 := by
    exact (natDegree_pow_le).trans (by omega)
  have hExponent : (exponent index C A d).natDegree ≤ 2 := by
    exact natDegree_mul_le.trans (by simpa only [natDegree_C,zero_add] using hPow)
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le hExponent (by simp)
  · simp

private theorem coeffSum_eq_eval_one (p : Polynomial ℕ) :
    polyCoeffSum p = p.eval 1 := by
  simp [polyCoeffSum, Polynomial.eval_eq_sum, Polynomial.sum]

private theorem coefficient_le (index C A d : ℕ) :
    polyCoeffSum ((wordPolynomial index C A d) + Polynomial.C 7) + 1 ≤
      10 * parameter index C A d := by
  have hLayout := ImpProgramResources.automatic_layoutAllowance (program index C A d)
  rw [program_weight] at hLayout
  rw [coeffSum_eq_eval_one]
  simp only [wordPolynomial, exponent, eval_add, eval_mul, eval_C, eval_pow,
    eval_X, eval_one, one_add_one_eq_two]
  dsimp [parameter, ImpPointwiseRuntime.autoLayout]
  omega

/-- The producer allocates at most a quadratic word polynomial. The
simulator's unary majorant evaluator contributes one extra L factor. -/
theorem width_ruler_le (index C A d : ℕ) (a : Input index) :
    UniformRamSimulationTime.widthRuler
      (wordPolynomial index C A d + Polynomial.C 7) (length a) ≤
        10 * parameter index C A d * (length a + 2) ^ 3 := by
  have hDegree := degree_le index C A d
  have hCoefficients := coefficient_le index C A d
  unfold UniformRamSimulationTime.widthRuler
  exact Nat.mul_le_mul hCoefficients
    (Nat.pow_le_pow_right (by omega) (by omega))

noncomputable def runtimeConstant : ℕ := MixedRulerCommandEnvelope.constant 3 10

private theorem cost_bound (index C A d : ℕ) (a : Input index) : cost index C A d a + 1 ≤ 200 * parameter index C A d * (ruler C A d a + 1) * (length a + 2) ^ 2 := by
    dsimp only [cost,parameter]
    ring_nf
    omega

private theorem native_bound (R W L K : ℕ) (hr : 1 ≤ R)
    (hk : K + 1 ≤ 200 * R * (W + 1) * (L + 2)^2) :
    54 * (10*K+1) + 18*L+97 ≤ 200000 * R * (W+1) * (L+2)^2 := by
    have hLength : L ≤ (L+2)^2 := by ring_nf; omega
    have hUnit : 1 ≤ R*(W+1) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hdom := Nat.mul_le_mul_right ((L+2)^2) hUnit
    change (54 * (10 * K + 1) + 18 * L + 97) ≤ _
    ring_nf at hk hdom hLength ⊢
    omega

private theorem code_bound (index C A d : ℕ) : ImpProgramResources.Com.literalBound (program index C A d) +
      ImpProgramResources.Com.weight (program index C A d) + 1 ≤ parameter index C A d := by
    have hLit := program_literals index C A d
    rw [program_weight]
    dsimp [parameter]
    omega

/-- Actual bit-time bound. W may have a dimension-dependent exponent in m,
but this theorem's exponent ten in binary input length is absolute. -/
theorem token_time_le (index C A d : ℕ) (a : Input index) :
    tokenTime index C A d a ≤ runtimeConstant *
      (parameter index C A d) ^ 8 * (ruler C A d a + 1) ^ 2 * (length a + 2) ^ 10 := by
  let R := parameter index C A d
  let W := ruler C A d a
  let L := length a
  have hR : 1≤R := by
    change 1≤_+100
    exact (show 1≤100 by decide).trans (Nat.le_add_left _ _)
  have hk := native_bound R W L (cost index C A d a) hR (cost_bound index C A d a)
  exact MixedRulerCommandEnvelope.bound (program index C A d) (wordPolynomial index C A d) a.1
    (cost index C A d a) R W 3 10 3 (code_bound index C A d)
    (Nat.succ_le_succ (degree_le index C A d)) hk (width_ruler_le index C A d a)

end FairDivision.Optimization.MixedRulerTokensTM2
