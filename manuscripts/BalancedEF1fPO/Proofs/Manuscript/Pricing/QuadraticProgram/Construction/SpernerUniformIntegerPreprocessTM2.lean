import BalancedEF1fPO.Proofs.Manuscript.Pricing.QuadraticProgram.Construction.SpernerUniformIntegerPreprocessRAM
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Witnesses.SparseExplicitMinorLayoutCore
import ArithmeticPrograms.Machines.LaxCanonicalDomainRamTM2
import ArithmeticPrograms.LinearProgramming.LaxLengthResetPrelude
import Mathlib.Tactic

/-!
# Uniform finite-machine preprocessing from the original rational instance

No agent count is fixed in this theorem: n is physically present in the
ordinary input and the same source handles all n<=m instances. The product
scaling, maximum scan and Pareto-gap denominator computation have polynomial
word width and polynomial instruction count in the original input.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FairDivision.FE.SpernerUniformIntegerPreprocessTM2

open FairDivision.FE
open SpernerUniformIntegerPreprocessRAM SpernerGramDenominatorRAM
open FairDivision.Optimization
open LaxCanonicalDomainRamTM2 LaxLengthResetPrelude FiniteTM2
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds
open Lax759944.BinaryWordEncoding Lax759944Proofs.RamToTM
open Polynomial

def framed : Com := .seq lengthReset program

def layout : Lax808846Proofs.Compile.Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout framed

def extent (a : Case) (name : String) : ℕ :=
  if name ∈ ["fe.reference.s", "fe.reference.n", "fe.reference.d",
    "fe.scaled.s", "fe.scaled.n", "fe.scaled.d"] then n a * a.m else 0

noncomputable def sourceTime : Polynomial ℕ := C 72 * X ^ 2 + C 473 * X + C 186

noncomputable def wordPolynomial : Polynomial ℕ :=
  C 10000 * (X + C 1) ^ 4 +
    C (Lax109476Proofs.RamTransfer.layoutAllowance layout + 4)

noncomputable def timePolynomial : Polynomial ℕ := C (layout.const + 1) * sourceTime + C 1

theorem parameters_le_bits (a : Case) :
    let R := bitSize (inputWords a)
    n a ≤ R ∧ a.m ≤ R ∧ n a * a.m ≤ R ∧
      rationalTableInputBits a.values ≤ R ∧ (V a).size ≤ 2 + 2 * R := by
  dsimp only
  let R := bitSize (inputWords a)
  have hN := fixedAgentValuation_coordinates_le_bits a.values
  have hL := rationalTableInputBits_le_fixedAgentValuationWords a.values
  have hprefix : bitSize (fixedAgentValuationWordTape a.values) ≤ R := by
    simp [R, inputWords, Lax109476Proofs.EncodingSize.bitSize_cons]
  have hn : 1 ≤ n a := by unfold n; omega
  have hm : 1 ≤ a.m := hn.trans a.enoughItems
  have hnN : n a ≤ n a * a.m := Nat.le_mul_of_pos_right _ (by omega)
  have hmN : a.m ≤ n a * a.m := Nat.le_mul_of_pos_left _ (by omega)
  have hc : n a * a.m ≤ R := hN.trans hprefix
  have hl : rationalTableInputBits a.values ≤ R := hL.trans hprefix
  exact ⟨hnN.trans hc,hmN.trans hc,hc,hl,(V_size a).trans (by omega)⟩

theorem coefficient_size (a : Case) :
    (coefficient a).size ≤ 5 + 3 * bitSize (inputWords a) := by
  obtain ⟨_, hm, _, _, hV⟩ := parameters_le_bits a
  have h1 := size_mul_le 2 a.m
  have h2 := size_mul_le (2 * a.m) (V a)
  have h3 := size_add_one_le (2 * a.m * V a)
  have hmSize := (size_le_self a.m).trans hm
  rw [show (2 : ℕ).size = 2 by decide] at h1
  unfold coefficient
  omega

theorem gram_base_size (a : Case) :
    (gramBase (n a + 1) (coefficient a)).size ≤
      1000 * (bitSize (inputWords a) + 1) ^ 3 := by
  let R := bitSize (inputWords a)
  have hn : n a ≤ R := (parameters_le_bits a).1
  have hsize := SpernerGramDenominatorRAM.gramBase_size (n a + 1) (coefficient a)
  have hrSize : (n a + 1).size ≤ R + 1 := (size_le_self _).trans (by omega)
  have hC : (coefficient a).size ≤ 5 + 3 * R := coefficient_size a
  have hsum : n a + 1 + 2 + (n a + 1).size + 2 * (coefficient a).size ≤ 8 * R + 14 := by omega
  have hmajor :
      24 + 4 * (n a + 1) * (n a + 1 + 2 + (n a + 1).size +
        2 * (coefficient a).size) + 4 * (n a + 1).size + 4 * (coefficient a).size ≤
      24 + 4 * (R + 1) * (8 * R + 14) + 4 * (R + 1) + 4 * (5 + 3 * R) := by
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) hsum) 24)
      (Nat.mul_le_mul_left 4 hrSize)) (Nat.mul_le_mul_left 4 hC)
  refine hsize.trans (hmajor.trans ?_)
  change _ ≤ 1000 * (R + 1)^3
  nlinarith only [Nat.zero_le R, Nat.zero_le (R^2), Nat.zero_le (R^3)]

theorem wordBound_width (a : Case) :
    (wordBound a).size + 1 + Lax109476Proofs.RamTransfer.layoutAllowance layout ≤
      wordPolynomial.eval (bitSize (inputWords a)) := by
  let R := bitSize (inputWords a)
  let L := rationalTableInputBits a.values
  let M := fixedAgentProductScaleM L
  let S := scaledHeight L
  let G := gramBase (n a + 1) (coefficient a)
  obtain ⟨hn, hm, hN, hL, hV⟩ := parameters_le_bits a
  have hM : M.size = L + 3 := by simp [M, fixedAgentProductScaleM, Nat.size_pow]
  have hS : S.size = 3 + 2 * L := by simp [S, scaledHeight, Nat.size_pow]; omega
  have hG : G.size ≤ 1000 * (R + 1)^3 := gram_base_size a
  change rationalTableInputBits a.values ≤ R at hL
  change L ≤ R at hL
  have hnSize := (size_le_self (n a)).trans hn
  have hmSize := (size_le_self a.m).trans hm
  have hNSize := (size_le_self (n a * a.m)).trans hN
  have hp := size_pow_le M 2
  have ht := size_mul_le 2 (M ^ 2)
  have hN4 := size_mul_le 4 (n a * a.m)
  have hm2 := size_mul_le 2 a.m
  have h1 := size_add_le (2 * M ^ 2) S
  have h2 := size_add_le (2 * M ^ 2 + S) (4 * (n a * a.m))
  have h3 := size_add_le (2 * M ^ 2 + S + 4 * (n a * a.m)) (n a)
  have h4 := size_add_le (2 * M ^ 2 + S + 4 * (n a * a.m) + n a) a.m
  have h5 := size_add_le (2 * M ^ 2 + S + 4 * (n a * a.m) + n a + a.m) (V a)
  have h6 := size_add_le (2 * M ^ 2 + S + 4 * (n a * a.m) + n a + a.m + V a) G
  have h7 := size_add_le
    (2 * M ^ 2 + S + 4 * (n a * a.m) + n a + a.m + V a + G) (2 * a.m)
  have h8 := size_add_le
    (2 * M ^ 2 + S + 4 * (n a * a.m) + n a + a.m + V a + G + 2 * a.m) 100
  rw [show (2 : ℕ).size = 2 by decide] at ht hm2
  rw [show (4 : ℕ).size = 3 by decide] at hN4
  rw [show (100 : ℕ).size = 7 by decide] at h8
  have hlinear : (wordBound a).size ≤ 1000 * (R + 1) ^ 3 + 16 * R + 40 := by
    change Nat.size
      (2 * M ^ 2 + S + 4 * (n a * a.m) + n a + a.m + V a + G + 2 * a.m + 100) ≤ _
    change n a ≤ R at hn
    change a.m ≤ R at hm
    change n a * a.m ≤ R at hN
    change (V a).size ≤ 2 + 2*R at hV
    change (n a).size ≤ R at hnSize
    change a.m.size ≤ R at hmSize
    change (n a * a.m).size ≤ R at hNSize
    omega
  simp only [wordPolynomial, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  change _ ≤ 10000 * (R + 1)^4 + _
  have pow : (R + 1)^3 ≤ (R + 1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have wide : R + 1 ≤ (R + 1)^4 := Nat.le_self_pow (by decide) _
  omega

theorem runCost_bound (a : Case) : runCost a ≤ sourceTime.eval (bitSize (inputWords a)) := by
  obtain ⟨hn, _, hN, hL, _⟩ := parameters_le_bits a
  have hM : (fixedAgentProductScaleM (rationalTableInputBits a.values)).size =
      rationalTableInputBits a.values + 3 := by
    simp [fixedAgentProductScaleM, Nat.size_pow]
  have hproduct := Nat.mul_le_mul
    (show 72 * rationalTableInputBits a.values + 449 ≤ 72 * bitSize (inputWords a) + 449 by omega) hN
  simp only [sourceTime, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  dsimp only [runCost]
  rw [hM]
  nlinarith

theorem input_bounded (a : Case) :
    ∀ z ∈ (inputWords a).length :: inputWords a, z < wordBound a := by
  let M := fixedAgentProductScaleM (rationalTableInputBits a.values)
  have hheight := fixedAgentFlatRational_height_le_inputBits a.values
    (rationalTableInputBits a.values) le_rfl
  obtain ⟨h1, hM, hm, hN, hn, _, _, _, _, _⟩ := resources a
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · simp only [inputWords, List.length_cons, fixedAgentValuationWordTape_length]
    dsimp only [wordBound]
    simp only [n] at *
    omega
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact hn
    · simp only [fixedAgentValuationWordTape, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false,or_assoc] at hz
      rcases hz with rfl | rfl | hz
      · exact hm
      · simpa [n] using hN
      · rcases hz with hz | hz | hz
        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
          exact (rationalSign_le_one q).trans_lt h1
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
          obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
          exact (hheight t).1.trans_lt hM
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
          obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
          exact (hheight t).2.trans_lt hM

theorem output_bounded (a : Case) :
    ∀ z ∈ outputWords a, z < wordBound a := by
  obtain ⟨h1, _, hm, hN, hn, _, hS, hV, hGram, _⟩ := resources a
  have hD : D a < wordBound a := by unfold D; dsimp only [gramBase] at hGram; omega
  intro z hz
  simp only [outputWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with (rfl | rfl | rfl) | hz
  · exact hn
  · exact hV
  · exact hD
  · simp only [fixedAgentValuationWordTape, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false,or_assoc] at hz
    rcases hz with rfl | rfl | hz
    · exact hm
    · simpa using hN
    · rcases hz with hz | hz | hz
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
        exact (rationalSign_le_one q).trans_lt h1
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
        exact (scaled_height a q hq).1.trans_lt hS
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
        exact (scaled_height a q hq).2.trans_lt hS

/-- One uniform finite-working-alphabet machine performs all denominator
clearing, maximum-value and Pareto-gap computations from the original table. -/
theorem finitePolytime : FinitePolytime
    (fun a : Case => encode (inputWords a)) encode outputWords := by
  apply finitePolytime_of_bounded_runs inputWords outputWords framed layout wordBound
    (fun a => 3 + runCost a) extent wordPolynomial
    (timePolynomial + C (3 * layout.const))
    (Lax109476Proofs.RamAutomaticLayout.layout_ok framed)
  · intro a
    let v := (wordBound a).size + 1
    have hb : wordBound a ≤ 2 ^ v := (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [v]; omega))
    have hw : v + Lax109476Proofs.RamTransfer.layoutAllowance layout ≤
        simulationWordWidth wordPolynomial (inputWords a) := by
      have h := wordBound_width a
      have hmaj := polynomial_eval_le_simpleMajorant wordPolynomial (bitSize (inputWords a))
      dsimp [simulationWordWidth, v]
      omega
    exact sparseFE_layoutFits_of_base_le_pow layout (wordBound a) v _
      (resources a).1 (by dsimp [v]; omega) hb hw
  · intro a z hz
    have hzB : z < wordBound a := by
      rcases List.mem_append.mp hz with hin | hout
      · exact input_bounded a z hin
      · exact output_bounded a z hout
    have hs := Nat.size_le_size hzB.le
    have hw := wordBound_width a
    exact (Nat.lt_size_self z).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  · exact input_bounded
  · intro a
    obtain ⟨τ, hr, hout⟩ := program_spec a _ rfl
    have hreset := lengthReset_run (wordBound a) (extent a) (inputWords a)
      (by have h := (resources a).1; omega)
    exact ⟨τ, by simpa [framed] using hreset.seq hr, hout⟩
  · intro a
    have hcost := runCost_bound a
    simp only [timePolynomial, eval_add, eval_mul, eval_C]
    nlinarith

end FairDivision.FE.SpernerUniformIntegerPreprocessTM2
