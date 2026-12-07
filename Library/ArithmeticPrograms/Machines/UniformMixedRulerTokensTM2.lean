import ArithmeticPrograms.RAM.UniformMixedRulerTokensRAM
import FairDivision.Computation.Optimization.Convexity.MixedRulerCommandEnvelope

/-!
# One actual finite token machine for runtime agent and item dimensions

The only selected source constants are C,a,d and fixed header positions.
Both n and m are read from the literal input. The source count is charged
at the actual mixed ruler and the allocated register width has degree four,
independent of n. This is the uniform producer used before a reservoir-
padded selected-minor computation.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 50000

namespace FairDivision.Optimization.UniformMixedRulerTokensTM2

open UniformMixedRulerTokensRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Compile Lax759944.BinaryWordEncoding
open Lax759944Proofs.RamToTM Polynomial FinitePointwiseRuntime

noncomputable def wordPolynomial (ni mi C a d : ℕ) : Polynomial ℕ :=
  exponent ni mi C a d + Polynomial.C
    (Lax109476Proofs.RamTransfer.layoutAllowance
      (ImpPointwiseRuntime.autoLayout (program ni mi C a d)))

noncomputable def time (ni mi C a d : ℕ) (input : Input ni mi) : ℕ :=
  ImpPointwiseRuntime.time (program ni mi C a d)
    (ImpPointwiseRuntime.autoLayout (program ni mi C a d))
    (wordPolynomial ni mi C a d) input.1 (cost ni mi C a d input)

/-- A single finite computer for all n,m, and every canonical source word. -/
noncomputable def computer (ni mi C a d : ℕ) : Computer
    (fun input : Input ni mi => encode input.1) encode (outputWords C a d)
    (time ni mi C a d) := by
  apply ImpPointwiseRuntime.of_spec (fun input : Input ni mi => input.1)
    (outputWords C a d) (program ni mi C a d) (base ni mi C a d)
    (cost ni mi C a d) extent (wordPolynomial ni mi C a d)
  · intro input u hu
    obtain ⟨h6, hLen, hL, hConstants, hW, hWords⟩ := resources ni mi C a d input
    exact (List.mem_cons.mp hu).elim (fun h => h ▸ hLen) (hWords u)
  · exact program_spec ni mi C a d
  · intro input w hw
    apply Lax109476Proofs.RamTransfer.layout_fits
    · simp [exponent, length]
    · simpa only [wordPolynomial, eval_add, eval_C, length] using hw
  · intro input u hu
    obtain ⟨h6, hLen, hL, hConstants, hW, hWords⟩ := resources ni mi C a d input
    have hUnder : u < base ni mi C a d input := by
      rcases List.mem_append.mp hu with hInput | hOutput
      · exact (List.mem_cons.mp hInput).elim (fun h => h ▸ hLen) (hWords u)
      · simp only [outputWords, List.mem_replicate] at hOutput
        rcases hOutput with ⟨_, rfl⟩
        omega
    exact hUnder.trans_le (Nat.pow_le_pow_right (by decide) (by
      simp only [base, wordPolynomial, eval_add,eval_C,length]; omega))

def parameter (ni mi C a d : ℕ) := C + a + d + ni + mi + UniformMixedRulerTokensRAM.syntaxWeight + 100

private theorem degree_le (ni mi C a d : ℕ) :
    ((wordPolynomial ni mi C a d) + Polynomial.C 7).natDegree ≤ 4 := by
  have hX : ((X : Polynomial ℕ) + 2).natDegree ≤ 1 := by
    exact (natDegree_add_le _ _).trans (by simp)
  have hPow : (((X : Polynomial ℕ) + 2) ^ 4).natDegree ≤ 4 := by
    exact natDegree_pow_le.trans (by omega)
  have hExponent : (exponent ni mi C a d).natDegree ≤ 4 := by
    exact natDegree_mul_le.trans (by simpa only [natDegree_C,zero_add] using hPow)
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_add_le _ _).trans (max_le hExponent (by simp))) (by simp)

private theorem coeffSum_eq_eval_one (p : Polynomial ℕ) :
    polyCoeffSum p = p.eval 1 := by
  simp [polyCoeffSum, Polynomial.eval_eq_sum, Polynomial.sum]

theorem width_ruler_le (ni mi C a d : ℕ) (input : Input ni mi) :
    UniformRamSimulationTime.widthRuler
      (wordPolynomial ni mi C a d + Polynomial.C 7) (length input) ≤
        100 * parameter ni mi C a d * (length input + 2) ^ 5 := by
  have hDegree := degree_le ni mi C a d
  have hLayout := ImpProgramResources.automatic_layoutAllowance (program ni mi C a d)
  rw [program_weight] at hLayout
  have hCoefficients : polyCoeffSum (wordPolynomial ni mi C a d + Polynomial.C 7) + 1 ≤
      100 * parameter ni mi C a d := by
    rw [coeffSum_eq_eval_one]
    simp only [wordPolynomial, exponent, eval_add, eval_mul, eval_C, eval_pow,
      eval_X, eval_ofNat]
    dsimp [parameter, ImpPointwiseRuntime.autoLayout]
    omega
  unfold UniformRamSimulationTime.widthRuler
  exact Nat.mul_le_mul hCoefficients
    (Nat.pow_le_pow_right (by omega) (by omega))

noncomputable def runtimeConstant : ℕ := MixedRulerCommandEnvelope.constant 5 100

private theorem cost_bound (ni mi C a d : ℕ) (input : Input ni mi) : cost ni mi C a d input + 1 ≤
      200 * parameter ni mi C a d * (ruler C a d input + 1) * (length input + 2) ^ 2 := by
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

private theorem code_bound (ni mi C a d : ℕ) : ImpProgramResources.Com.literalBound (program ni mi C a d) +
      ImpProgramResources.Com.weight (program ni mi C a d) + 1 ≤ parameter ni mi C a d := by
    have hLiteral := program_literals ni mi C a d
    have hWeight := program_weight ni mi C a d
    dsimp [parameter]
    omega

/-- Absolute degree fourteen in the ordinary binary length, before the
actual mixed output ruler is substituted. This theorem has one machine
for all agent counts; n occurs solely in `ruler`, through a literal read. -/
theorem time_le (ni mi C a d : ℕ) (input : Input ni mi) :
    time ni mi C a d input ≤ runtimeConstant *
      (parameter ni mi C a d) ^ 8 * (ruler C a d input + 1) ^ 2 *
        (length input + 2) ^ 14 := by
  let R := parameter ni mi C a d
  let W := ruler C a d input
  let L := length input
  have hR : 1≤R := by
    change 1≤_+100
    exact (show 1≤100 by decide).trans (Nat.le_add_left _ _)
  have hk := native_bound R W L (cost ni mi C a d input) hR (cost_bound ni mi C a d input)
  exact MixedRulerCommandEnvelope.bound (program ni mi C a d) (wordPolynomial ni mi C a d) input.1
    (cost ni mi C a d input) R W 5 100 5 (code_bound ni mi C a d)
    (Nat.succ_le_succ (degree_le ni mi C a d)) hk (width_ruler_le ni mi C a d input)

end FairDivision.Optimization.UniformMixedRulerTokensTM2
