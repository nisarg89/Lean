import ArithmeticPrograms.RAM.FixedAgentCandidateFrameSliceRAM
import Lax109476Proofs.RamBitLength
import FairDivision.Computation.Optimization.Convexity.ImpProgramResources
import Lax759944Proofs.Encoding
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-!
# Small-width production of a mixed dimension/bit-length ruler

The machine emits W zero words, where W=C*(m+1)^A*(L+1)^d and L is the
literal binary input length. It computes W in ordinary small registers;
it never constructs the large natural 2^W. A separate finite-state codec
turns the zero-word tokens into the binary digits of that reservoir.

Both exponent loops occur in the actual source code. Their bounds are
literals, so their syntax and automatic layout do not grow with A or d.
The counted source work depends on the actual W, and the required word
width is quadratic in L with an explicit coefficient polynomial in the
exponents. This is the crucial distinction from padding a RAM word to
L^A bits before beginning the computation.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.MixedRulerTokensRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding Polynomial
open FairDivision.FE.CandidateFrameSliceRAM
open Lax109476Proofs.RamBitLength

abbrev Input (index : ℕ) :=
  {xs : List ℕ // index < xs.length ∧ xs[index]! ≤ bitSize xs}

def items {index : ℕ} (a : Input index) : ℕ := a.1[index]!
def length {index : ℕ} (a : Input index) : ℕ := bitSize a.1

def ruler (C A d : ℕ) {index : ℕ} (a : Input index) : ℕ :=
  C * (items a + 1) ^ A * (length a + 1) ^ d

def outputWords (C A d : ℕ) {index : ℕ} (a : Input index) :=
  List.replicate (ruler C A d a) 0

abbrev inputArray : String := "fe.ruler.input"

def measureBody : Com :=
  .seq (.assign "bits.v" (.get inputArray (.var "fe.ruler.i")))
    (.seq bitLength
      (.seq (.assign "fe.ruler.L"
        (.add (.var "fe.ruler.L") (.add (.var "bits.k") (.lit 1))))
        (.assign "fe.ruler.i" (.add (.var "fe.ruler.i") (.lit 1)))))

def measure : Com :=
  .seq (.assign "fe.ruler.L" (.lit 0))
    (.seq (.assign "fe.ruler.i" (.lit 0))
      (.while (.lt (.var "fe.ruler.i") (.var "minor.n")) measureBody))

def multiplyBody : Com :=
  .seq (.assign "fe.ruler.W" (.mul (.var "fe.ruler.W") (.var "fe.ruler.base")))
    (.assign "fe.ruler.t" (.add (.var "fe.ruler.t") (.lit 1)))

def power (exponent : ℕ) : Com :=
  .seq (.assign "fe.ruler.limit" (.lit exponent))
    (.seq (.assign "fe.ruler.t" (.lit 0))
      (.while (.lt (.var "fe.ruler.t") (.var "fe.ruler.limit")) multiplyBody))

def prepare (index C A d : ℕ) : Com :=
  .seq (.assign "fe.ruler.W" (.lit C))
    (.seq (.assign "fe.ruler.base" (.add (.get inputArray (.lit index)) (.lit 1)))
      (.seq (power A)
        (.seq (.assign "fe.ruler.base" (.add (.var "fe.ruler.L") (.lit 1)))
          (power d))))

def writeBody : Com :=
  .seq (.write (.lit 0))
    (.assign "fe.ruler.t" (.add (.var "fe.ruler.t") (.lit 1)))

def writeTokens : Com :=
  .seq (.assign "fe.ruler.t" (.lit 0))
    (.while (.lt (.var "fe.ruler.t") (.var "fe.ruler.W")) writeBody)

def program (index C A d : ℕ) : Com :=
  .seq (loadFrame inputArray)
    (.seq measure (.seq (prepare index C A d) writeTokens))

def extent {index : ℕ} (a : Input index) (name : String) :=
  if name = inputArray then a.1.length else 0

/-- A degree-two width ruler; the potentially large output count occurs
inside its coefficient's binary bound, never as its polynomial degree. -/
noncomputable def exponent (index C A d : ℕ) : Polynomial ℕ :=
  Polynomial.C (C + A + d + index + 100) * (X + 1) ^ 2

noncomputable def base (index C A d : ℕ) (a : Input index) : ℕ :=
  2 ^ (exponent index C A d).eval (length a)

def cost (index C A d : ℕ) (a : Input index) : ℕ :=
  100 * (length a + 1) ^ 2 + 100 * (C + A + d + index + 1) +
    20 * (ruler C A d a + 1)

private theorem prefix_bits_le (xs : List ℕ) (k : ℕ) :
    bitSize (xs.take k) ≤ bitSize xs := by
  have h := congrArg bitSize (List.take_append_drop k xs)
  rw [Lax109476Proofs.EncodingSize.bitSize_append] at h
  omega

private theorem prefix_bits_succ (xs : List ℕ) (k : ℕ) (hk : k < xs.length) :
    bitSize (xs.take (k + 1)) = bitSize (xs.take k) + Nat.size xs[k] + 1 := by
  rw [List.take_succ_eq_append_getElem hk,
    Lax109476Proofs.EncodingSize.bitSize_append]
  simp [Lax759944Proofs.Encoding.bitSize_cons, Nat.size_eq_bits_len, Nat.add_assoc]

/-- All source data and every arithmetic intermediate of the two power
loops fit this small-width base, including the zero-token loop counter. -/
theorem resources (index C A d : ℕ) (a : Input index) :
    3 < base index C A d a ∧ a.1.length < base index C A d a ∧
    length a + 2 < base index C A d a ∧
    C + A + d + index + 2 < base index C A d a ∧
    ruler C A d a + 1 < base index C A d a ∧
    ∀ u ∈ a.1, u < base index C A d a := by
  let L := length a
  let E := (C + A + d + index + 100) * (L + 1) ^ 2
  have hL : a.1.length ≤ L := Lax759944Proofs.Encoding.length_le_bitSize a.1
  have hm : items a ≤ L := a.2.2
  have hPowL : L + 1 ≤ 2 ^ (L + 1) := (Nat.lt_two_pow_self (n := L + 1)).le
  have hPowC : C ≤ 2 ^ C := (Nat.lt_two_pow_self (n := C)).le
  have hRuler : ruler C A d a ≤ 2 ^ (C + (A + d) * (L + 1)) := by
    calc
      ruler C A d a ≤ 2 ^ C * (2 ^ (L + 1)) ^ A * (2 ^ (L + 1)) ^ d := by
        unfold ruler
        gcongr
        omega
      _ = 2 ^ (C + (A + d) * (L + 1)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
  have hE : C + (A + d) * (L + 1) + 2 ≤ E := by
    dsimp [E]
    nlinarith [Nat.zero_le (A + d), Nat.zero_le (L * L)]
  have hExtraExponent : C + A + d + index + L + 10 ≤ E := by
    have hLinear : L + 1 ≤ (L + 1)^2 := Nat.le_self_pow (by decide) _
    have hTimes : L ≤ (C + A + d + index + 100) * L := by
      simpa only [one_mul] using Nat.mul_le_mul_right L
        (by omega : 1 ≤ C + A + d + index + 100)
    calc
      C + A + d + index + L + 10 ≤
          (C + A + d + index + 100) * (L + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      _ ≤ E := Nat.mul_le_mul_left _ hLinear
  have hExtra : C + A + d + index + L + 10 < 2 ^ E := by
    apply (Nat.lt_two_pow_self (n := C + A + d + index + L + 10)).trans_le
    exact Nat.pow_le_pow_right (by decide) hExtraExponent
  have hW : ruler C A d a + 1 < 2 ^ E := by
    have hP : 2 ^ (C + (A + d) * (L + 1)) * 4 ≤ 2 ^ E := by
      simpa [Nat.pow_add] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hE
    have hPos := Nat.two_pow_pos (C + (A + d) * (L + 1))
    omega
  have hBase : base index C A d a = 2 ^ E := by
    simp [base, exponent, E, L]
  rw [hBase]
  refine ⟨by omega, by omega, by omega, by omega, hW, ?_⟩
  intro u hu
  exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu).trans_le
    (Nat.pow_le_pow_right (by decide) (by change L + 1 ≤ E; omega))

/-- The actual length scan reads every original word exactly once; the
existing proved halving command counts that word's binary digits. -/
theorem measure_spec (xs : List ℕ) (B : ℕ)
    (hB : 3 < B) (hLength : bitSize xs + 2 < B)
    (hWords : ∀ u ∈ xs, u < B) :
    Spec B (fun σ => σ.arrs inputArray = xs ∧ σ.vars "minor.n" = xs.length)
      measure (fun σ τ => τ.arrs = σ.arrs ∧ τ.vars "minor.n" = xs.length ∧
        τ.vars "fe.ruler.L" = bitSize xs ∧ τ.out = σ.out)
      ((12 * bitSize xs + 50) * xs.length + 10) := by
  let I := fun σ : Env => σ.arrs inputArray = xs ∧ σ.vars "minor.n" = xs.length ∧
    σ.vars "fe.ruler.i" ≤ xs.length ∧
    σ.vars "fe.ruler.L" = bitSize (xs.take (σ.vars "fe.ruler.i"))
  have hCount : xs.length < B :=
    (Lax759944Proofs.Encoding.length_le_bitSize xs).trans_lt (by omega)
  have hStep : Spec B (fun σ => I σ ∧ σ.vars "fe.ruler.i" < xs.length)
      measureBody (fun σ τ => I τ ∧ τ.vars "fe.ruler.i" = σ.vars "fe.ruler.i" + 1)
      (12 * bitSize xs + 46) := by
    intro σ ⟨hI, hi⟩
    let k := σ.vars "fe.ruler.i"
    have hk : k < xs.length := hi
    have hu := hWords xs[k] (List.getElem_mem hk)
    have hSize : Nat.size xs[k] ≤ bitSize xs := by
      have hPrefix := prefix_bits_le xs (k + 1)
      rw [prefix_bits_succ xs k hk] at hPrefix
      omega
    have hPrefix := prefix_bits_le xs k
    have hNext := prefix_bits_succ xs k hk
    have hNextBound := prefix_bits_le xs (k + 1)
    let υ := σ.setVar "bits.v" xs[k]
    have hRead : Run B (.assign "bits.v" (.get inputArray (.var "fe.ruler.i"))) σ υ 3 := by
      apply Run.assign
      apply evalB_get (evalB_var (B := B) (σ := σ) (x := "fe.ruler.i") (hk.trans hCount))
      · rw [hI.1]
        change xs[k]? = some xs[k]
        simp [hk]
      · exact hu
    obtain ⟨θ, hBits, hZero, hBitCount⟩ :=
      bitLength_spec B xs[k] (by omega) hu υ (by simp [υ])
    have hReadBits := hRead.seq hBits
    have hArrayθ : θ.arrs inputArray = xs :=
      (hReadBits.frame_arr inputArray (by decide)).trans hI.1
    have hCountθ : θ.vars "minor.n" = xs.length :=
      (hReadBits.frame_var "minor.n" (by decide)).trans hI.2.1
    have hIndexθ : θ.vars "fe.ruler.i" = k :=
      hReadBits.frame_var "fe.ruler.i" (by decide)
    have hLengthθ : θ.vars "fe.ruler.L" = bitSize (xs.take k) :=
      (hReadBits.frame_var "fe.ruler.L" (by decide)).trans hI.2.2.2
    have hTail : Spec B (fun η => η.arrs inputArray = xs ∧
        η.vars "minor.n" = xs.length ∧ η.vars "fe.ruler.i" = k ∧
        η.vars "fe.ruler.L" = bitSize (xs.take k) ∧ η.vars "bits.k" = Nat.size xs[k])
        (.seq (.assign "fe.ruler.L"
          (.add (.var "fe.ruler.L") (.add (.var "bits.k") (.lit 1))))
          (.assign "fe.ruler.i" (.add (.var "fe.ruler.i") (.lit 1))))
        (fun _ τ => I τ ∧ τ.vars "fe.ruler.i" = k + 1) 10 := by
      intro η hη
      run_vcg
      all_goals simp_all [I, Env.setVar, Bop.apply_add, k]
      all_goals omega
    obtain ⟨τ, hTailRun, hInv, hNextIndex⟩ :=
      hTail θ ⟨hArrayθ, hCountθ, hIndexθ, hLengthθ, hBitCount⟩
    have hTrace : Run B measureBody σ τ (3 + ((12 * Nat.size xs[k] + 6) + 10)) := by
      simpa only [measureBody] using hRead.seq (hBits.seq hTailRun)
    exact ⟨τ, hTrace.mono (by omega), hInv, hNextIndex⟩
  have hLoop := Spec.forRangeZero "fe.ruler.i" "minor.n" I xs.length
    (12 * bitSize xs + 46) hCount
    (by intro σ h; exact h.2.2.1)
    (by intro σ h; exact h.2.1) hStep
  intro σ hσ
  let υ := σ.setVar "fe.ruler.L" 0
  have hAssign : Run B (.assign "fe.ruler.L" (.lit 0)) σ υ 2 := by
    apply Run.assign
    exact evalB_lit (by omega)
  obtain ⟨τ, hRun, hInv, hDone⟩ := hLoop υ (by simp [I, υ, hσ.1, hσ.2])
  have hTrace : Run B measure σ τ (2 + ((12 * bitSize xs + 46 + 4) * xs.length + 6)) := by
    simpa only [measure] using hAssign.seq hRun
  refine ⟨τ, hTrace.mono (by
      rw [show 12 * bitSize xs + 46 + 4 = 12 * bitSize xs + 50 by omega]
      omega),
    hTrace.frame_arrs_eqOn (by decide), hInv.2.1, ?_, hTrace.out_eq (by decide)⟩
  simpa only [hDone, List.take_length] using hInv.2.2.2

/-- Literal repeated multiplication, including exponent zero. `hProducts`
provides exactly the per-prefix bound used by the physical loop. -/
theorem power_spec (B accumulator multiplier e : ℕ)
    (hB : 3 < B) (hExponent : e + 1 < B) (hMultiplier : multiplier < B)
    (hProducts : ∀ t ≤ e, accumulator * multiplier ^ t < B) :
    Spec B (fun σ => σ.vars "fe.ruler.W" = accumulator ∧
        σ.vars "fe.ruler.base" = multiplier)
      (power e) (fun σ τ => τ.vars "fe.ruler.W" = accumulator * multiplier ^ e ∧
        τ.vars "fe.ruler.base" = multiplier ∧ τ.arrs = σ.arrs ∧ τ.out = σ.out ∧
        τ.vars "fe.ruler.L" = σ.vars "fe.ruler.L") (12 * e + 12) := by
  let I := fun σ : Env => σ.vars "fe.ruler.limit" = e ∧
    σ.vars "fe.ruler.base" = multiplier ∧ σ.vars "fe.ruler.t" ≤ e ∧
    σ.vars "fe.ruler.W" = accumulator * multiplier ^ σ.vars "fe.ruler.t"
  have hStep : Spec B (fun σ => I σ ∧ σ.vars "fe.ruler.t" < e) multiplyBody
      (fun σ τ => I τ ∧ τ.vars "fe.ruler.t" = σ.vars "fe.ruler.t" + 1) 8 := by
    intro σ ⟨hI, ht⟩
    dsimp only [I] at hI
    have hOld := hProducts (σ.vars "fe.ruler.t") (by omega)
    have hNew := hProducts (σ.vars "fe.ruler.t" + 1) (by omega)
    rw [pow_succ] at hNew
    run_vcg
    all_goals simp_all [multiplyBody, I, Bop.apply_mul, Bop.apply_add, pow_succ,
      Nat.mul_assoc, Env.setVar]
    all_goals omega
  have hLoop := Spec.forRangeZero "fe.ruler.t" "fe.ruler.limit" I e 8
    (by omega) (by intro σ h; exact h.2.2.1)
    (by intro σ h; exact h.1) hStep
  intro σ hσ
  let υ := σ.setVar "fe.ruler.limit" e
  have hAssign : Run B (.assign "fe.ruler.limit" (.lit e)) σ υ 2 := by
    apply Run.assign
    exact evalB_lit (by omega)
  obtain ⟨τ, hRun, hInv, hDone⟩ := hLoop υ (by simp [I, υ, hσ.1, hσ.2])
  have hTrace : Run B (power e) σ τ (2 + ((8 + 4) * e + 6)) := by
    simpa only [power] using hAssign.seq hRun
  refine ⟨τ, hTrace.mono (by omega), ?_, hInv.2.1,
    hTrace.frame_arrs_eqOn (by simp [power, multiplyBody, Com.warrs]),
    hTrace.out_eq (by simp [power, multiplyBody, Com.NoWrite]),
    hTrace.frame_var _ (by simp [power, multiplyBody, Com.wvars])⟩
  simpa only [hDone] using hInv.2.2.2

/-- Uniform source command beginning at the literal original input, with
no precomputed W, length table, or counter on its initial memory. -/
theorem program_spec (index C A d : ℕ) (a : Input index) :
    Spec (base index C A d a)
      (fun σ => σ = initEnv (extent a) (a.1.length :: a.1))
      (program index C A d)
      (fun _ τ => τ.out = outputWords C A d a) (cost index C A d a) := by
  let B := base index C A d a
  obtain ⟨h3, hLen, hL, hConstants, hW, hWords⟩ := resources index C A d a
  have hLoad := loadFrame_spec B inputArray a.1 hLen hWords
  have hMeasure := measure_spec a.1 B h3 hL hWords
  have hm : items a + 1 < B := by
    have hItems : items a ≤ length a := a.2.2
    omega
  have hAgentPower : ∀ t ≤ A, C * (items a + 1) ^ t < B := by
    intro t ht
    have hMon := Nat.pow_le_pow_right (by omega : 1 ≤ items a + 1) ht
    have hOne := Nat.one_le_pow d (length a + 1) (by omega)
    have hMul := Nat.mul_le_mul_left C hMon
    have hFull : C * (items a + 1) ^ A ≤ ruler C A d a := by
      unfold ruler
      exact Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hLengthPower : ∀ t ≤ d, C * (items a + 1) ^ A * (length a + 1) ^ t < B := by
    intro t ht
    have hMon := Nat.pow_le_pow_right (by omega : 1 ≤ length a + 1) ht
    exact (Nat.mul_le_mul_left _ hMon).trans_lt (by simpa [ruler] using (show ruler C A d a < B by omega))
  have hFirst := power_spec B C (items a + 1) A h3 (by omega) hm hAgentPower
  have hSecond := power_spec B (C * (items a + 1) ^ A) (length a + 1) d h3
    (by omega) (by omega) hLengthPower
  let I := fun O σ : Env => σ.vars "fe.ruler.W" = ruler C A d a ∧
    σ.vars "fe.ruler.t" ≤ ruler C A d a ∧
    σ.out = O.out ++ List.replicate (σ.vars "fe.ruler.t") 0
  have hWrite : Spec B (fun σ => σ.vars "fe.ruler.W" = ruler C A d a)
      writeTokens (fun σ τ => τ.out = σ.out ++ outputWords C A d a)
      (12 * ruler C A d a + 6) := by
    intro σ hσ
    have hStep : Spec B (fun τ => I σ τ ∧ τ.vars "fe.ruler.t" < ruler C A d a)
        writeBody (fun τ υ => I σ υ ∧ υ.vars "fe.ruler.t" = τ.vars "fe.ruler.t" + 1) 8 := by
      intro τ ⟨hI, ht⟩
      run_vcg
      all_goals simp_all [writeBody, I, List.replicate_succ', List.append_assoc,
        Env.setVar, Bop.apply_add]
      all_goals omega
    have hLoop := Spec.forRangeZero "fe.ruler.t" "fe.ruler.W" (I σ)
      (ruler C A d a) 8 (by omega)
      (by intro τ h; exact h.2.1) (by intro τ h; exact h.1) hStep
    obtain ⟨τ, hRun, hPost, hCount⟩ := hLoop σ (by simp [I, hσ])
    exact ⟨τ, by simpa [writeTokens] using hRun, by
      simpa [I, outputWords, hCount] using hPost.2.2⟩
  have hCell : (a.1).getD index 0 = items a := by
    rw [List.getD_eq_getElem _ _ a.2.1]
    exact (getElem!_pos a.1 index a.2.1).symm
  have hInputWords := Lax759944Proofs.Encoding.length_le_bitSize a.1
  have hScanWork := Nat.mul_le_mul_left (12 * bitSize a.1 + 50) hInputWords
  apply Spec.mono (K := 12 * a.1.length + 9 +
    (((12 * bitSize a.1 + 50) * a.1.length + 10) +
      ((2 + (5 + ((12 * A + 12) + (4 + (12 * d + 12))))) +
        (12 * ruler C A d a + 6))))
  · intro σ hσ
    subst σ
    run_vcg [hLoad, hMeasure, hFirst, hSecond, hWrite]
    all_goals simp_all [program, prepare, extent, initEnv, B, hCell,
      items, length, ruler, outputWords, Env.setVar, Bop.apply_add]
    all_goals first | omega | nlinarith
  · simp only [cost, length]
    nlinarith [hScanWork]

/-- Literal values may vary with C,A,d,index, but the code shape and every
layout name remain identical. This is a single absolute source-size family. -/
theorem program_template (index C A d : ℕ) :
    ImpProgramResources.Com.template (program index C A d) =
      ImpProgramResources.Com.template (program 0 0 0 0) := by
  simp [program, prepare, power, ImpProgramResources.Com.template,
    ImpProgramResources.Cond.template, ImpProgramResources.Expr.template]

def syntaxWeight := ImpProgramResources.Com.weight (program 0 0 0 0)

theorem program_weight (index C A d : ℕ) :
    ImpProgramResources.Com.weight (program index C A d) = syntaxWeight := by
  exact (ImpProgramResources.template_resources (program_template index C A d)).2.1

/-- The largest varying source literal is a numerical dimension/exponent,
not its exponential value W. -/
theorem program_literals (index C A d : ℕ) :
    ImpProgramResources.Com.literalBound (program index C A d) ≤ C + A + d + index + 3 := by
  simp [program, prepare, power, measure, measureBody, multiplyBody, writeTokens, writeBody,
    loadFrame, FairDivision.FE.sparseReadWordArray, FairDivision.FE.sparseWordInputBody,
    bitLength, bitLengthLoop, bitLengthStep, ImpProgramResources.Com.literalBound,
    ImpProgramResources.Cond.literalBound, ImpProgramResources.Expr.literalBound,
    Lax808846Proofs.Compile.condExpr]
  omega

end FairDivision.Optimization.MixedRulerTokensRAM
