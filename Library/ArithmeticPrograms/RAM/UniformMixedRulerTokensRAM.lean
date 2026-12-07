import Mathlib.Data.List.GetD
import ArithmeticPrograms.RAM.VariablePowerRAM

/-!
# One runtime-dimension source for the mixed reservoir ruler

Unlike the fixed-exponent convenience wrapper, this command reads the
agent count from its input and executes the exponent a*(n+1) as a real
loop. Only the absolute constants C,a,d and the two field positions occur
in its finite code. Its emitted count is
C*((n+2)*(m+1))^(a*(n+1))*(L+1)^d.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace FairDivision.Optimization.UniformMixedRulerTokensRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding Polynomial
open FairDivision.FE.CandidateFrameSliceRAM
open MixedRulerTokensRAM (inputArray measure multiplyBody writeTokens power)

abbrev Input (agentIndex itemIndex : ℕ) :=
  {xs : List ℕ // agentIndex < xs.length ∧ itemIndex < xs.length ∧
    xs[agentIndex]! ≤ bitSize xs ∧ xs[itemIndex]! ≤ bitSize xs}

def agents {ni mi : ℕ} (input : Input ni mi) := input.1[ni]!
def items {ni mi : ℕ} (input : Input ni mi) := input.1[mi]!
def length {ni mi : ℕ} (input : Input ni mi) := bitSize input.1

def ruler (C a d : ℕ) {ni mi : ℕ} (input : Input ni mi) : ℕ :=
  C * ((agents input + 2) * (items input + 1)) ^ (a * (agents input + 1)) *
    (length input + 1) ^ d

def outputWords (C a d : ℕ) {ni mi : ℕ} (input : Input ni mi) :=
  List.replicate (ruler C a d input) 0


def prepare (ni mi C a d : ℕ) : Com :=
  .seq (.assign "fe.ruler.W" (.lit C))
    (.seq (.assign "fe.ruler.base"
      (.mul (.add (.get inputArray (.lit ni)) (.lit 2))
        (.add (.get inputArray (.lit mi)) (.lit 1))))
      (.seq (.assign "fe.ruler.limit"
        (.mul (.lit a) (.add (.get inputArray (.lit ni)) (.lit 1))))
        (.seq powerVariable
          (.seq (.assign "fe.ruler.base" (.add (.var "fe.ruler.L") (.lit 1)))
            (power d)))))

def program (ni mi C a d : ℕ) : Com :=
  .seq (loadFrame inputArray)
    (.seq measure (.seq (prepare ni mi C a d) writeTokens))

def extent {ni mi : ℕ} (input : Input ni mi) (name : String) :=
  if name = inputArray then input.1.length else 0

/-- An absolute degree-four small-register width polynomial. -/
noncomputable def exponent (ni mi C a d : ℕ) : Polynomial ℕ :=
  Polynomial.C (C + a + d + ni + mi + 100) * (X + 2) ^ 4

noncomputable def base (ni mi C a d : ℕ) (input : Input ni mi) :=
  2 ^ (exponent ni mi C a d).eval (length input)

def cost (ni mi C a d : ℕ) (input : Input ni mi) :=
  100 * (C + a + d + ni + mi + 1) * (length input + 1) ^ 2 +
    20 * (ruler C a d input + 1)

/-- Every power prefix fits the same small base, even though its number of
output tokens can have a linear-in-n exponent in the item count. -/
theorem resources (ni mi C a d : ℕ) (input : Input ni mi) :
    6 < base ni mi C a d input ∧ input.1.length < base ni mi C a d input ∧
    length input + 2 < base ni mi C a d input ∧
    C + a * (agents input + 1) + d + ni + mi +
      (agents input + 2) * (items input + 1) + 10 < base ni mi C a d input ∧
    ruler C a d input + 1 < base ni mi C a d input ∧
    ∀ u ∈ input.1, u < base ni mi C a d input := by
  let L := length input
  let E := (C + a + d + ni + mi + 100) * (L + 2) ^ 4
  have hn : agents input ≤ L := input.2.2.2.1
  have hm : items input ≤ L := input.2.2.2.2
  have hLength := Lax759944Proofs.Encoding.length_le_bitSize input.1
  have hSmall : L + 2 ≤ 2 ^ (L + 2) := (Nat.lt_two_pow_self (n := _)).le
  have hBase : (agents input + 2) * (items input + 1) ≤ 2 ^ (2 * (L + 2)) := by
    calc
      _ ≤ 2 ^ (L + 2) * 2 ^ (L + 2) := by gcongr <;> omega
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hW : ruler C a d input ≤
      2 ^ (C + 2 * a * (L + 1) * (L + 2) + d * (L + 1)) := by
    have hC : C ≤ 2 ^ C := (Nat.lt_two_pow_self (n := C)).le
    have hL : L + 1 ≤ 2 ^ (L + 1) := (Nat.lt_two_pow_self (n := _)).le
    calc
      _ ≤ 2 ^ C * (2 ^ (2 * (L + 2))) ^ (a * (L + 1)) *
          (2 ^ (L + 1)) ^ d := by
        unfold ruler
        exact Nat.mul_le_mul (Nat.mul_le_mul hC
          ((Nat.pow_le_pow_left hBase _).trans (Nat.pow_le_pow_right (by positivity)
            (Nat.mul_le_mul_left a (by dsimp [L] at hn ⊢; omega))))) (Nat.pow_le_pow_left hL d)
      _ = _ := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
  have hE : C + 2 * a * (L + 1) * (L + 2) + d * (L + 1) + 2 ≤ E := by
    dsimp [E]
    ring_nf
    omega
  have hExtra : C + a * (agents input + 1) + d + ni + mi +
      (agents input + 2) * (items input + 1) + L + 20 < 2 ^ E := by
    apply (Nat.lt_two_pow_self (n := _)).trans_le
    apply Nat.pow_le_pow_right (by decide)
    have he := Nat.mul_le_mul_left a (show agents input+1 ≤ L+1 by omega)
    have hb := Nat.mul_le_mul (show agents input+2 ≤ L+2 by omega) (show items input+1 ≤ L+1 by omega)
    dsimp [E]
    ring_nf at he hb ⊢
    omega
  have hPos := Nat.two_pow_pos (C + 2 * a * (L + 1) * (L + 2) + d * (L + 1))
  have hLarge : ruler C a d input + 1 < 2 ^ E := by
    have hPower : 4 * 2 ^ (C + 2 * a * (L + 1) * (L + 2) + d * (L + 1)) ≤ 2 ^ E := by
      simpa [Nat.pow_add, Nat.mul_comm] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hE
    omega
  have hbe : base ni mi C a d input=2^E := by simp [base,exponent,E,L]
  rw [hbe]
  change 6 < 2 ^ E ∧ _
  change input.val.length ≤ L at hLength
  refine ⟨by omega, by omega, by omega, by omega, hLarge, ?_⟩
  intro u hu
  exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu).trans_le
    (Nat.pow_le_pow_right (by decide) (by change L+1≤E; dsimp [E]; ring_nf; omega))

/-- The actual initialized runtime-n ruler source. No computed dimension,
length, exponent, or token counter is supplied on its initial memory. -/
theorem program_spec (ni mi C a d : ℕ) (input : Input ni mi) :
    Spec (base ni mi C a d input)
      (fun σ => σ = initEnv (extent input) (input.1.length :: input.1))
      (program ni mi C a d) (fun _ τ => τ.out = outputWords C a d input)
      (cost ni mi C a d input) := by
  let B := base ni mi C a d input
  obtain ⟨h6, hLen, hL, hConstants, hW, hWords⟩ := resources ni mi C a d input
  let multiplier := (agents input + 2) * (items input + 1)
  let e := a * (agents input + 1)
  have hMultiplier : 1 ≤ multiplier := by exact Nat.mul_pos (by omega : 0 < agents input + 2) (by omega : 0 < items input + 1)
  have hPrefix : ∀ t ≤ e, C * multiplier ^ t < B := by
    intro t ht
    have hFirst := Nat.mul_le_mul_left C (Nat.pow_le_pow_right hMultiplier ht)
    have hFull : C * multiplier ^ e ≤ ruler C a d input := by
      unfold ruler
      exact Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hTail : ∀ t ≤ d, C * multiplier ^ e * (length input + 1) ^ t < B := by
    intro t ht
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ht)).trans_lt
      (by simpa [ruler, multiplier, e] using (show ruler C a d input < B by omega))
  have hLoad := loadFrame_spec B inputArray input.1 hLen hWords
  have hMeasure := MixedRulerTokensRAM.measure_spec input.1 B (by omega) hL hWords
  have hFirst := powerVariable_spec B C multiplier e (by omega) (by omega)
    (by dsimp [multiplier]; omega) hPrefix
  have hSecond := MixedRulerTokensRAM.power_spec B (C * multiplier ^ e)
    (length input + 1) d (by omega) (by omega) (by omega) hTail
  have hWrite : Spec B (fun σ => σ.vars "fe.ruler.W" = ruler C a d input)
      writeTokens (fun σ τ => τ.out = σ.out ++ outputWords C a d input)
      (12 * ruler C a d input + 6) := by
    intro σ hσ
    let I := fun τ : Env => τ.vars "fe.ruler.W" = ruler C a d input ∧
      τ.vars "fe.ruler.t" ≤ ruler C a d input ∧
      τ.out = σ.out ++ List.replicate (τ.vars "fe.ruler.t") 0
    have hStep : Spec B (fun τ => I τ ∧ τ.vars "fe.ruler.t" < ruler C a d input)
        MixedRulerTokensRAM.writeBody
        (fun τ υ => I υ ∧ υ.vars "fe.ruler.t" = τ.vars "fe.ruler.t" + 1) 8 := by
      intro τ ⟨hI, ht⟩
      run_vcg
      all_goals simp_all [MixedRulerTokensRAM.writeBody, I, List.replicate_succ',
        List.append_assoc, Env.setVar, Bop.apply_add]
      all_goals omega
    have hLoop := Spec.forRangeZero "fe.ruler.t" "fe.ruler.W" I
      (ruler C a d input) 8 (by omega) (by intro τ h; exact h.2.1)
      (by intro τ h; exact h.1) hStep
    obtain ⟨τ, hRun, hPost, hCount⟩ := hLoop σ (by simp [I, hσ])
    exact ⟨τ, by simpa [writeTokens] using hRun, by
      simpa [I, outputWords, hCount] using hPost.2.2⟩
  have hnCell : input.1.getD ni 0 = agents input := by
    simp [agents, List.getD_eq_getElem, input.2.1]
  have hmCell : input.1.getD mi 0 = items input := by
    simp [items, List.getD_eq_getElem, input.2.2.1]
  have hn : agents input ≤ length input := input.2.2.2.1
  have hm : items input ≤ length input := input.2.2.2.2
  have hInputWords := Lax759944Proofs.Encoding.length_le_bitSize input.1
  have hScan := Nat.mul_le_mul_left (12*bitSize input.1+50) hInputWords
  have he := Nat.mul_le_mul_left a (Nat.add_le_add_right hn 1)
  apply Spec.mono (K := 12*input.1.length+9+((12*bitSize input.1+50)*input.1.length+10+
    (2+(10+(7+(12*e+6+(4+(12*d+12)))))+(12*ruler C a d input+6))))
  · intro σ hσ
    subst σ
    run_vcg [hLoad, hMeasure, hFirst, hSecond, hWrite]
    all_goals simp_all [program, prepare, extent, initEnv, B, hnCell, hmCell,
      agents, items, length, ruler, multiplier, e, Env.setVar, Bop.apply_add, Bop.apply_mul]
    all_goals first | omega | nlinarith
  · simp only [cost,length,e] at he ⊢
    ring_nf at hScan he ⊢
    omega

theorem program_template (ni mi C a d : ℕ) :
    ImpProgramResources.Com.template (program ni mi C a d) =
      ImpProgramResources.Com.template (program 0 0 0 0 0) := by
  simp [program, prepare, power, powerVariable, ImpProgramResources.Com.template,
    ImpProgramResources.Cond.template, ImpProgramResources.Expr.template]

def syntaxWeight := ImpProgramResources.Com.weight (program 0 0 0 0 0)

theorem program_weight (ni mi C a d : ℕ) :
    ImpProgramResources.Com.weight (program ni mi C a d) = syntaxWeight :=
  (ImpProgramResources.template_resources (program_template ni mi C a d)).2.1

theorem program_literals (ni mi C a d : ℕ) :
    ImpProgramResources.Com.literalBound (program ni mi C a d) ≤ C + a + d + ni + mi + 3 := by
  simp [program, prepare, power, powerVariable, MixedRulerTokensRAM.measure, MixedRulerTokensRAM.measureBody,
    multiplyBody, writeTokens, MixedRulerTokensRAM.writeBody, loadFrame,
    FairDivision.FE.sparseReadWordArray, FairDivision.FE.sparseWordInputBody,
    Lax109476Proofs.RamBitLength.bitLength, Lax109476Proofs.RamBitLength.bitLengthLoop,
    Lax109476Proofs.RamBitLength.bitLengthStep, ImpProgramResources.Com.literalBound,
    ImpProgramResources.Cond.literalBound, ImpProgramResources.Expr.literalBound,
    Lax808846Proofs.Compile.condExpr]
  omega

end FairDivision.Optimization.UniformMixedRulerTokensRAM
