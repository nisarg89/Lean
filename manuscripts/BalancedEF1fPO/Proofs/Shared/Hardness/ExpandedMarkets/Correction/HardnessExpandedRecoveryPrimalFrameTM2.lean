import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryPrimalFrameRAM
import ArithmeticPrograms.Machines.FixedAgentBoundedWordProgramTM2
import ArithmeticPrograms.Machines.FiniteTM2Polytime
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Uniform finite polynomial readers for both recovery optimal primals

The literal certificate itself bounds its variable primal/dual extent.
The retained source matrices bound the source dimension. Consequently
one explicit instruction polynomial and the standard loader word base
handle both physical prefix readers for arbitrary source sizes.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryPrimalFrameTM2

open RecoveryPrimalFrameRAM
open Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.EncodingSize
open Lax109476Proofs.RationalSizeBounds
open Lax109476Proofs.WordDecoding
open FairDivision.Optimization
open FairDivision.Optimization.FiniteTM2
open Polynomial

def readHeight (L : ℕ) : ℕ := 2 ^ (L + 3)

noncomputable def instructionPolynomial : Polynomial ℕ :=
  ((14 + ((36 * (X + 4) + 115) * (X * X) + 24) +
    ((36 * (X + 4) + 115) * (X * X) + 24)) + 2 +
    ((36 * (X + 4) + 115) * X + 24) + ((36 * (X + 4) + 115) * X + 24)) + 20 +
  (4 + (33 * X + 18) + ((36 * (X + 4) + 82) * X + 30)) +
  (4 + (77 * (X * X) + 24)) +
  (2 + 2 + (35 * (X * X) + 6) + (35 * (X * X) + 6) + 2 + (35 * X + 6) + (35 * X + 6))

theorem parameters {kind : Kind} (a : Input kind) :
    a.source.market.1.agents ≤ bitSize (words a) ∧
    a.source.market.1.agents * a.source.market.1.agents ≤ bitSize (words a) ∧
    cols kind a.source.market.1.agents + rows kind a.source.market.1.agents ≤ bitSize (words a) ∧
    (words a).length ≤ bitSize (words a) := by
  let L := bitSize (words a)
  have hSource := CommonLPFreshQueryResources.parameters a.source.market.1
  have hPart : bitSize (RationalMarketInputRAM.words a.source.market.1) ≤ L := by
    simp only [L, words, CommonPriceInputRAM.words, bitSize_append]
    omega
  have hLength : (words a).length ≤ L := Lax759944Proofs.Encoding.length_le_bitSize (words a)
  have hReplyLength : (Lax109476.RationalEncoding.encodeCertificate (.optimal a.primal a.dual)).length =
      1 + 3 * (cols kind a.source.market.1.agents + rows kind a.source.market.1.agents) := by
    simp [encodeOptimalCertificate_flat, encodeVector_length, Nat.add_comm]
  have hPayload : cols kind a.source.market.1.agents + rows kind a.source.market.1.agents ≤ L := by
    simp only [words, List.length_append, hReplyLength] at hLength
    omega
  exact ⟨hSource.1.trans hPart, hSource.2.1.trans hPart, hPayload, hLength⟩

/-- The standard linear-bit loader base covers all parser indices. -/
theorem source_spec {kind : Kind} (a : Input kind) :
    let B := FairDivision.FE.BoundedWordProgramTM2.base 0 (words a)
    Spec B
      (fun σ => σ = Lax808846Proofs.Imp.initEnv (extent a) ((words a).length :: words a))
      (program kind) (fun _ τ => τ.out = answer a)
      (programCost kind a.source.market.1.agents (readHeight (bitSize (words a)))) := by
  dsimp
  let L := bitSize (words a)
  let B := FairDivision.FE.BoundedWordProgramTM2.base 0 (words a)
  rcases FairDivision.FE.BoundedWordProgramTM2.base_numeric 0 (words a) with
    ⟨hB, _, hLength, _, _⟩
  rcases parameters a with ⟨hN, hN2, hPayload, _⟩
  have small (k : ℕ) (hk : Nat.size k ≤ L + 20) : k < B :=
    (Nat.lt_size_self k).trans_le (Nat.pow_le_pow_right (by decide) hk)
  have hRead : readHeight L < B := by
    apply small
    simp [readHeight, Nat.size_pow]
  have hFour : 4 < B := small 4 (by
    have hSize : Nat.size 4 = 3 := by decide
    omega)
  have hDimNumber : cols kind a.source.market.1.agents + rows kind a.source.market.1.agents +
      a.source.market.1.agents * a.source.market.1.agents + a.source.market.1.agents + 10 ≤
        3 * L + 10 := by omega
  have hMul := size_mul_le 3 L
  have hAdd := size_add_le (3 * L) 10
  have hL := size_le_self L
  have hThree : Nat.size 3 = 2 := by decide
  have hTen : Nat.size 10 = 4 := by decide
  rw [hThree] at hMul
  rw [hTen] at hAdd
  have hDim : cols kind a.source.market.1.agents + rows kind a.source.market.1.agents +
      a.source.market.1.agents * a.source.market.1.agents + a.source.market.1.agents + 10 < B := by
    apply small
    have hMono := Nat.size_le_size hDimNumber
    omega
  have hWords : ∀ u ∈ words a, u ≤ readHeight L := by
    intro u hu
    exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  intro σ hσ
  subst σ
  exact from_initEnv a B (readHeight L) hFour hRead
    (Nat.one_le_pow (L + 3) 2 (by decide)) hDim hLength hWords

/-- Every physical source instruction is included in one polynomial. -/
theorem cost_le {kind : Kind} (a : Input kind) :
    programCost kind a.source.market.1.agents (readHeight (bitSize (words a))) ≤
      instructionPolynomial.eval (bitSize (words a)) := by
  rcases parameters a with ⟨hN, _, hPayload, _⟩
  have hSize : Nat.size (readHeight (bitSize (words a))) = bitSize (words a) + 4 := by
    simp [readHeight, Nat.size_pow]
  simp only [programCost, CommonPriceInputRAM.programCost, RationalMarketInputRAM.programCost,
    RecoveryOptimalReplyRAM.readOptimalReplyTailCost, RecoveryOptimalReplyRAM.copyAllocationPrefixCost,
    FairDivision.FE.RationalSquareDataWriterRAM.cost, instructionPolynomial,
    eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
  rw [hSize]
  gcongr

/-- No runtime, layout, dimension or word-cap premise remains. -/
theorem parser_finiteTuringPolytime (kind : Kind) :
    FinitePolytime (fun a : Input kind => encode (words a)) encode answer := by
  apply FairDivision.FE.BoundedWordProgramTM2.finitePolytime_of_inputBaseSpec
    words id answer (program kind) extent 0
    (fun a => programCost kind a.source.market.1.agents (readHeight (bitSize (words a))))
    instructionPolynomial
  · exact source_spec
  · exact cost_le

end RecoveryPrimalFrameTM2
end FairDivision.FE.Hardness
