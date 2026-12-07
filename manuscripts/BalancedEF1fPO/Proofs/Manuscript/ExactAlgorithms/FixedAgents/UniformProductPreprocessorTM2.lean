import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.UniformProductPreprocessorRAM
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Witnesses.SparseExplicitMinorLayoutCore
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentFullPreprocessorWordBounds
import ArithmeticPrograms.RAM.ImpPointwiseRuntime
import ArithmeticPrograms.Machines.FinitePointwiseRuntime

/-!
# Uniform actual finite-machine ordinary product preprocessing

There is one source command, automatic layout and TM2 for all runtime n,m
in the positive n≤m branch. The binary width and source work are bounded by
absolute-degree polynomials in the literal original grouped rational input.
The actual simulator's pointwise clock is retained, then bounded by one
fixed polynomial. No n-dependent polynomial is chosen before this result.
Source writing only.
-/

set_option autoImplicit false

namespace FairDivision.FE.UniformProductPreprocessorTM2

open FairDivision.FE UniformProductPreprocessorRAM
open FairDivision.Optimization ImpPointwiseRuntime FinitePointwiseRuntime FiniteTM2
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RationalSizeBounds Lax759944.BinaryWordEncoding
open Lax759944Proofs.RamToTM Polynomial

abbrev Input := UniformProductPreprocessorRAM.Input

def layout := ImpPointwiseRuntime.autoLayout program

/-- n and m are bounded as numbers here because the nonempty rectangular
source physically contains all n*m entries. -/
theorem parameters (a : Input) :
    let R := bitSize (inputWords a)
    a.n ≤ R ∧ a.m ≤ R ∧ a.n*a.m ≤ R ∧ rationalTableInputBits a.values ≤ R := by
  dsimp only
  have hN := fixedAgentValuation_coordinates_le_bits a.values
  have hL := rationalTableInputBits_le_fixedAgentValuationWords a.values
  have hPrefix : bitSize (fixedAgentValuationWordTape a.values) ≤ bitSize (inputWords a) := by
    simp [inputWords,fixedAgentProductInputWords,fixedInput,
      Lax109476Proofs.EncodingSize.bitSize_cons]
  have hm : 1 ≤ a.m := a.positive.trans_le a.enough
  have hnN : a.n ≤ a.n*a.m := by nlinarith
  have hmN : a.m ≤ a.n*a.m := by nlinarith [a.positive]
  exact ⟨hnN.trans (hN.trans hPrefix),hmN.trans (hN.trans hPrefix),
    hN.trans hPrefix,hL.trans hPrefix⟩

/-- The prior fixed-n affine estimate is polynomial uniformly because n
itself is bounded by the literal original input. No new scaling analysis. -/
theorem base_width (a : Input) :
    (fixedAgentFullPreprocessorBase a.values).size ≤
      1000000*(bitSize (inputWords a)+1)^3 := by
  let R := bitSize (inputWords a)
  obtain ⟨hn,hm,hN,hL⟩ := parameters a
  have hOriginal : bitSize (fixedAgentProductInputWords (fixedInput a)) ≤ R := by
    simp [R,inputWords,Lax109476Proofs.EncodingSize.bitSize_cons]
  have hBase := fixedAgentFullPreprocessorBase_bits_affine a.positive (fixedInput a)
  have hnSize : a.n.size ≤ R := (size_le_self _).trans hn
  have hSuccSize : (a.n+1).size ≤ R+1 := (size_le_self _).trans (by omega)
  have hInner : (a.n + 1) + 14 + (a.n + 1).size ≤ 2 * R + 16 := by
    omega
  have hDimensionProduct := Nat.mul_le_mul
    (by omega : a.n + 1 ≤ R + 1) hInner
  have hConstant : fixedAgentPreprocessorAffineConstant a.n ≤
      3000+200*(R+2+(18+7*(8+R+(R+1)*(2*R+16)))) := by
    unfold fixedAgentPreprocessorAffineConstant fixedAgentEtaAffineConstant
    omega
  have hSlope : fixedAgentPreprocessorAffineSlope a.n ≤
      200*(3+7*(3+6*(R+1))) := by
    unfold fixedAgentPreprocessorAffineSlope fixedAgentEtaAffineSlope
    gcongr
  have hBound := hBase.trans (Nat.add_le_add hConstant
    (Nat.mul_le_mul hSlope hOriginal))
  dsimp only [fixedInput] at hBound
  have hQuadratic :
      3000 + 200 * (R + 2 + (18 + 7 * (8 + R + (R + 1) * (2 * R + 16)))) +
        200 * (3 + 7 * (3 + 6 * (R + 1))) * R ≤ 1000000 * (R + 1)^2 := by
    nlinarith only [Nat.zero_le R, Nat.zero_le (R * R)]
  exact hBound.trans (hQuadratic.trans (Nat.mul_le_mul_left 1000000
    (Nat.pow_le_pow_right (by omega : 1 ≤ R + 1) (by decide : 2 ≤ 3))))

noncomputable def wordPolynomial : Polynomial ℕ := C 1000000*(X+1)^3+
  C (Lax109476Proofs.RamTransfer.layoutAllowance layout+4)

noncomputable def sourcePolynomial : Polynomial ℕ := C 1000*(X+1)^2

theorem source_bound (a : Input) :
    runCost a ≤ sourcePolynomial.eval (bitSize (inputWords a)) := by
  obtain ⟨hn,hm,hN,hL⟩ := parameters a
  have hProduct := Nat.mul_le_mul
    (show 72*rationalTableInputBits a.values+449 ≤ 72*bitSize (inputWords a)+449 by omega) hN
  rw [runCost,fixedAgentFullPreprocessorCost_polynomial]
  simp only [sourcePolynomial,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_one]
  nlinarith

theorem input_bounded (a : Input) :
    ∀ z ∈ (inputWords a).length::inputWords a,z<fixedAgentFullPreprocessorBase a.values := by
  let B := fixedAgentFullPreprocessorBase a.values
  have hOld := fixedAgentFullPreprocessor_input_words_bounded a.values
  have hNumeric := fixedAgentFullPreprocessorBase_numeric a.values
  have hEta := fixedAgentEta_numericFit_of_den_lt B a.n a.m
    (rationalTableValueBound (fixedAgentProductScaledValues a.values)) a.positive
    hNumeric.2.2.2.2.2.2
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · simp only [inputWords,List.length_cons,fixedAgentProductInputWords,fixedInput,
      fixedAgentValuationWordTape_length]
    dsimp only [fixedAgentFullPreprocessorBase]
    omega
  · rcases List.mem_cons.mp hz with rfl|hz
    · omega
    · apply hOld z
      apply List.mem_cons_of_mem
      simpa only [fixedAgentProductInputWords,fixedInput] using hz

theorem layout_fits (a : Input) (w : ℕ)
    (hw : wordPolynomial.eval (bitSize (inputWords a)) ≤ w) :
    layout.FitsWords (fixedAgentFullPreprocessorBase a.values) w := by
  let B := fixedAgentFullPreprocessorBase a.values
  let v := B.size+1
  have hWidth := base_width a
  apply sparseFE_layoutFits_of_base_le_pow layout B v w
    (fixedAgentFullPreprocessorBase_numeric a.values).1 (by dsimp [v]; omega)
  · exact (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [v]; omega))
  · simp only [wordPolynomial,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_one] at hw
    dsimp only [v,B]
    omega

theorem words_fit (a : Input) : Lax759944.RamPolytime.FitsInWords
    (wordPolynomial.eval (bitSize (inputWords a)))
    (((inputWords a).length::inputWords a)++outputWords a) := by
  obtain ⟨τ,hRun,hOut⟩ := program_spec a _ rfl
  have hOutput : ∀ z∈outputWords a,z<fixedAgentFullPreprocessorBase a.values := by
    rw [←hOut]
    exact ImpPointwiseRuntime.Run.output_bounded hRun (by simp [initEnv])
  intro z hz
  have hzB : z < fixedAgentFullPreprocessorBase a.values := by
    rcases List.mem_append.mp hz with hin|hout
    · exact input_bounded a z hin
    · exact hOutput z hout
  have hSize := Nat.size_le_size hzB.le
  have hWidth := base_width a
  apply (Nat.lt_size_self z).trans_le
  apply Nat.pow_le_pow_right (by decide)
  simp only [wordPolynomial,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_one]
  omega

/-- The selected code is one actual uniform finite machine. Its clock is
still the real pointwise simulator ruler for the literal source run. -/
noncomputable def actual : Computer (fun a : Input => encode (inputWords a)) encode outputWords
    (fun a => ImpPointwiseRuntime.time program layout wordPolynomial (inputWords a) (runCost a)) :=
  ImpPointwiseRuntime.of_spec inputWords outputWords program
    (fun a => fixedAgentFullPreprocessorBase a.values) runCost extent wordPolynomial
    input_bounded program_spec layout_fits words_fit

/-- A single polynomial, including physical simulator and width-evaluator
costs. Every coefficient and the degree are fixed before n,m and the table. -/
noncomputable def timePolynomial : Polynomial ℕ :=
  let width := wordPolynomial+C 7
  let metadata := 10000000*(UniformRamInterpreterPushBound.pushConstant+1)*
    (3000*(ImpProgramResources.Com.literalBound program+
      ImpProgramResources.Com.weight program+1))^4*(width.natDegree+1)
  C metadata * (C 54*(C 10*sourcePolynomial+1)+C 18*X+C 97)^2 *
    (C (polyCoeffSum width+1)*(X+C 2)^(width.natDegree+1))^2

theorem actual_time_le (a : Input) :
    ImpPointwiseRuntime.time program layout wordPolynomial (inputWords a) (runCost a) ≤
      timePolynomial.eval (bitSize (inputWords a)) := by
  have h := ImpPointwiseRuntime.time_le_command_envelope program wordPolynomial
    (inputWords a) (runCost a)
  have hSource := source_bound a
  apply h.trans
  simp only [timePolynomial,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_one,
    UniformRamSimulationTime.widthRuler]
  gcongr

/-- Uniform polynomial ruler attached to the unchanged actual code. -/
noncomputable def computer : Computer (fun a : Input => encode (inputWords a)) encode outputWords
    (fun a => timePolynomial.eval (bitSize (inputWords a))) :=
  actual.weaken actual_time_le

/-- Explicitly fixed-degree polynomial time for a single runtime-n front. -/
theorem finitePolytime : FinitePolytime (fun a : Input => encode (inputWords a)) encode outputWords :=
  ⟨computer.toFiniteComputer timePolynomial (by intro a; rfl)⟩

/-- The constants in this elementary preprocessing stage do not depend on
n,m,L. This is actual machine time, not merely a counted source-operation bound. -/
theorem absolute_polynomial_bound :
    ∃ C k : ℕ,0<C ∧ 0<k ∧ ∀ a : Input,
      ImpPointwiseRuntime.time program layout wordPolynomial (inputWords a) (runCost a) ≤
        C*(bitSize (inputWords a)+2)^k := by
  refine ⟨polyCoeffSum timePolynomial+1,timePolynomial.natDegree+1,by omega,by omega,?_⟩
  intro a
  have hP := polynomial_eval_le_simpleMajorant timePolynomial (bitSize (inputWords a))
  apply (actual_time_le a).trans (hP.trans ?_)
  rw [polynomialSimpleMajorant_eval]
  apply Nat.mul_le_mul (Nat.le_succ _)
  apply (Nat.pow_le_pow_left (by omega :
    bitSize (inputWords a) + 1 ≤ bitSize (inputWords a) + 2) timePolynomial.natDegree).trans
  exact Nat.pow_le_pow_right (by omega : 1 ≤ bitSize (inputWords a) + 2) (Nat.le_succ _)

/-- Literal compatibility with the existing selected-minor producer. No
re-interpretation or supplied integer valuation table is inserted. -/
theorem output_eq_fixed (a : Input) : outputWords a =
    a.n :: fixedAgentProductPreprocessorOutputWords a.positive ⟨0,a.positive⟩
      (⟨a.m,a.values⟩ : FixedAgentProductInput a.n) := rfl

end FairDivision.FE.UniformProductPreprocessorTM2
