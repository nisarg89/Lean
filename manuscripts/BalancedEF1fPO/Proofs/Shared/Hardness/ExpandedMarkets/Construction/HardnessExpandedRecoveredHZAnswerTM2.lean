import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedRecoveredHZAnswerRAM
import ArithmeticPrograms.Machines.FixedAgentBoundedWordProgramTM2
import ArithmeticPrograms.Machines.BooleanWordCodecsTM2
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import ArithmeticPrograms.Machines.TM2HeterogeneousComposition
import Lax759944Proofs.Encoding
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Finite polynomial time for the literal recovered HZ answer

The existing input parser and rational-entry bit writer are used directly.
All read heights and write widths are derived from the actual record's
binary length. The output is then decoded by the existing finite
zero/one-word transducer to literal Boolean bits.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.RecoveredHZAnswerTM2

open RecoveredHZAnswerRAM
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.WordDecoding
open Lax109476Proofs.RationalSizeBounds
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport
open Polynomial

abbrev inputWords := CommonPriceInputRAM.words

def readHeight (L : ℕ) := 2 ^ (L + 3)
def writeWidth (L : ℕ) := 2 * L + 10

noncomputable def instructionPolynomial : Polynomial ℕ :=
  ((14 + ((36 * (X + 4) + 115) * (X * X) + 24) +
    ((36 * (X + 4) + 115) * (X * X) + 24)) + 2 +
    ((36 * (X + 4) + 115) * X + 24) + ((36 * (X + 4) + 115) * X + 24)) +
    2 + ((41 + 23 * (2 * X + 10)) * (X * X) + 6) +
    2 + ((41 + 23 * (2 * X + 10)) * X + 6)

theorem parameters (a : Input) :
    a.market.1.agents ≤ bitSize (inputWords a) ∧
    a.market.1.agents * a.market.1.agents + a.market.1.agents ≤ bitSize (inputWords a) ∧
    (inputWords a).length ≤ bitSize (inputWords a) := by
  have hLength := Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
  have hCount : (inputWords a).length =
      1 + 6 * (a.market.1.agents * a.market.1.agents) + 6 * a.market.1.agents := by
    simp [inputWords, CommonPriceInputRAM.words, RationalMarketInputRAM.words,
      encodeRows_length, encodeVector_length] <;> ring
  rw [hCount] at hLength
  exact ⟨by omega, by omega, Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)⟩

theorem source_spec (a : Input) :
    let L := bitSize (inputWords a)
    let B := FairDivision.FE.BoundedWordProgramTM2.base 0 (inputWords a)
    Lax808846Proofs.Reasoning.Spec B
      (fun σ => σ = Lax808846Proofs.Imp.initEnv (extent a)
        ((inputWords a).length :: inputWords a))
      program (fun _ τ => τ.out = words a)
      (programCost a.market.1.agents (readHeight L) (writeWidth L)) := by
  dsimp
  let L := bitSize (inputWords a)
  let H := readHeight L
  let B := FairDivision.FE.BoundedWordProgramTM2.base 0 (inputWords a)
  rcases parameters a with ⟨hA, hDim, hLengthBits⟩
  rcases FairDivision.FE.BoundedWordProgramTM2.base_numeric 0 (inputWords a) with
    ⟨hB, _, hLength, _, _⟩
  have small (z : ℕ) (hz : Nat.size z ≤ L + 20) : z < B :=
    (Nat.lt_size_self z).trans_le (Nat.pow_le_pow_right (by decide) hz)
  have hHSize : Nat.size H = L + 4 := by simp [H, readHeight, Nat.size_pow]
  have hHB : H < B := small H (by omega)
  have hDimB : a.market.1.agents * a.market.1.agents + a.market.1.agents + 1 < B := by
    apply small
    have h := size_add_le (a.market.1.agents * a.market.1.agents + a.market.1.agents) 1
    have hSmall := (size_le_self _).trans hDim
    norm_num at h
    omega
  have hWords : ∀ u ∈ inputWords a, u ≤ H := by
    intro u hu
    exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hFields : ∀ q, Lax109476Proofs.RationalArithmeticBounds.Height q H →
      2 * q.num.natAbs + 1 < B ∧ q.den < B := by
    intro q hq
    constructor
    · apply small
      have hMul := size_mul_le 2 H
      have hAdd := size_add_le (2 * H) 1
      have hMono := Nat.size_le_size (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hq.1) 1)
      norm_num at hMul hAdd
      have hTwo : (2 : ℕ).size = 2 := by decide
      rw [hTwo] at hMul
      omega
    · exact hq.2.trans_lt hHB
  have hSize : ∀ q, Lax109476Proofs.RationalArithmeticBounds.Height q H →
      (Equiv.intEquivNat q.num).size + q.den.size ≤ writeWidth L := by
    intro q hq
    have hZ := FairDivision.FE.natSize_intEquivNat_le q.num
    have hNum := Nat.size_le_size hq.1
    have hDen := Nat.size_le_size hq.2
    dsimp [writeWidth]
    omega
  exact from_initEnv a B H (writeWidth L) (by omega) hHB
    (Nat.one_le_pow _ _ (by decide))
    hDimB hLength hWords hFields hSize

theorem cost_le (a : Input) :
    programCost a.market.1.agents (readHeight (bitSize (inputWords a)))
      (writeWidth (bitSize (inputWords a))) ≤ instructionPolynomial.eval (bitSize (inputWords a)) := by
  have hA := (parameters a).1
  have hAA := Nat.mul_le_mul hA hA
  have hHeight : (readHeight (bitSize (inputWords a))).size = bitSize (inputWords a) + 4 := by
    simp [readHeight, Nat.size_pow]
  simp only [programCost, CommonPriceInputRAM.programCost, RationalMarketInputRAM.programCost,
    instructionPolynomial, hHeight, writeWidth,
    eval_add, eval_mul, eval_X, eval_ofNat]
  gcongr

/-- The complete reader and public-rational bit writer, including its
actual finite private alphabets and its input-derived resource bounds. -/
theorem bitWords_finiteTuringPolytime :
    FinitePolytime (fun a : Input => encode (inputWords a)) encode words := by
  apply FairDivision.FE.BoundedWordProgramTM2.finitePolytime_of_inputBaseSpec
    inputWords id words program extent 0
    (fun a => programCost a.market.1.agents (readHeight (bitSize (inputWords a)))
      (writeWidth (bitSize (inputWords a)))) instructionPolynomial
  · exact source_spec
  · exact cost_le

/-- Final literal Boolean output; no alphabet encoding is left implicit. -/
theorem answer_finiteTuringPolytime :
    FinitePolytime (fun a : Input => encode (inputWords a))
      (id : List Bool → List Bool) answer := by
  have hWords : FinitePolytime (fun a : Input => encode (inputWords a))
      (id : List Symbol → List Symbol) (fun a => encode (words a)) :=
    finiteChangeOutput bitWords_finiteTuringPolytime (fun _ => rfl)
  have h := FairDivision.Optimization.TM2HeterogeneousComposition.finite_comp hWords
    FairDivision.Optimization.BooleanWordCodecsTM2.decodeNaturalBits_finitePolytime
  apply finiteChangeOutput h
  intro a
  have hBit : LiteralBitEmitterRAM.bitWord = (fun b : Bool => if b then 1 else 0) := by
    funext b
    cases b <;> rfl
  simpa only [Function.comp_apply, id_eq, words, LiteralBitEmitterRAM.bitWords, hBit,
    FairDivision.Optimization.BooleanWordCodecsTM2.naturalBits] using
    FairDivision.Optimization.BooleanWordCodecsTM2.decodeNaturalBits_encode (answer a)

end FairDivision.FE.Hardness.RecoveredHZAnswerTM2
