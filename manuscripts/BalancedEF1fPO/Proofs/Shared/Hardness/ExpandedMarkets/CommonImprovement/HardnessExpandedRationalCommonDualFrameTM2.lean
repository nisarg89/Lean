import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonDualFrameRAM
import ArithmeticPrograms.Machines.FixedAgentBoundedWordProgramTM2
import ArithmeticPrograms.Machines.FiniteTM2Polytime
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Finite polynomial parser for the retained common-dual frame

The frame includes both source matrices and the literal optimal
certificate. Its own binary length bounds all parsed coordinates and
all variable dimensions. The output retains the source matrices and
the two dual banks used by the manuscript's minimal-price formula.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CommonDualFrameTM2

open CommonDualFrameRAM
open Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.EncodingSize
open Lax109476Proofs.RationalSizeBounds
open FairDivision.Optimization.FiniteTM2
open Polynomial

/-- Width selected from the literal parser input, independently of the
size of the LP query that produced its certificate. -/
def readHeight (L : ℕ) : ℕ := 2 ^ (L + 3)

noncomputable def instructionPolynomial : Polynomial ℕ :=
  let N := X * X + 2 + 3 * X
  (14 + ((36 * (X + 4) + 115) * (X * X) + 24) +
    ((36 * (X + 4) + 115) * (X * X) + 24)) + 8 +
  (4 + (33 * N + 18) + ((36 * (X + 4) + 82) * N + 30)) +
  (2 + 4 + (77 * X + 24) + 4 + (77 * X + 24) + 4 + (77 * X + 24)) +
  (70 * (X * X) + 70 * X + 30)

/-- The literal source matrices ensure that even the quadratic parser
extent is bounded by the input length. -/
theorem parameters (a : Input) :
    a.market.agents ≤ bitSize (words a) ∧
    a.market.agents * a.market.agents ≤ bitSize (words a) := by
  have hMarket := CommonLPFreshQueryResources.parameters a.market
  have hPart : bitSize (RationalMarketInputRAM.words a.market) ≤ bitSize (words a) := by
    simp only [words, bitSize_append]
    omega
  exact ⟨hMarket.1.trans hPart, hMarket.2.1.trans hPart⟩

/-- This parser requires no arithmetic base beyond the existing
linear-bit loader base; all rational arithmetic is imported parsing. -/
theorem source_spec (a : Input) :
    let B := FairDivision.FE.BoundedWordProgramTM2.base 0 (words a)
    Spec B
      (fun σ => σ = Lax808846Proofs.Imp.initEnv (extent a)
        ((words a).length :: words a)) program
      (fun _ τ => τ.out = answer a)
      (programCost a.market.agents (readHeight (bitSize (words a)))) := by
  dsimp
  let L := bitSize (words a)
  let B := FairDivision.FE.BoundedWordProgramTM2.base 0 (words a)
  rcases FairDivision.FE.BoundedWordProgramTM2.base_numeric 0 (words a) with
    ⟨hB, _, hLength, _, _⟩
  rcases parameters a with ⟨hA, hA2⟩
  have hWords : ∀ u ∈ words a, u ≤ readHeight L := by
    intro u hu
    exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hSmall (k : ℕ) (hk : Nat.size k ≤ L + 20) : k < B :=
    (Nat.lt_size_self k).trans_le (Nat.pow_le_pow_right (by decide) hk)
  have hRead : readHeight L < B := by
    apply hSmall
    simp [readHeight, Nat.size_pow]
  have hDimNumber : a.market.agents * a.market.agents + 2 +
      3 * a.market.agents + 1 ≤ 4 * L + 3 := by omega
  have hMul := size_mul_le 4 L
  have hAdd := size_add_le (4 * L) 3
  have hLsize := size_le_self L
  have hFour : Nat.size 4 = 3 := by decide
  have hThree : Nat.size 3 = 2 := by decide
  rw [hFour] at hMul
  rw [hThree] at hAdd
  have hDim : a.market.agents * a.market.agents + 2 + 3 * a.market.agents + 1 < B := by
    apply hSmall
    have hMono := Nat.size_le_size hDimNumber
    omega
  intro σ hσ
  subst σ
  exact from_initEnv a B (readHeight L) hB hRead
    (Nat.one_le_pow (L + 3) 2 (by decide)) hDim hLength hWords

/-- Counted instructions grow polynomially with actual frame bit length. -/
theorem cost_le (a : Input) :
    programCost a.market.agents (readHeight (bitSize (words a))) ≤
      instructionPolynomial.eval (bitSize (words a)) := by
  have hA := (parameters a).1
  have hSize : Nat.size (readHeight (bitSize (words a))) = bitSize (words a) + 4 := by
    simp [readHeight, Nat.size_pow]
  simp only [programCost, RationalMarketInputRAM.programCost,
    RecoveryOptimalReplyRAM.readOptimalReplyTailCost,
    RationalCommonLP.row_card, RationalCommonLP.var_card,
    RationalCommonLP.copyCommonDualBanksCost, emitCost,
    instructionPolynomial, eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
  rw [hSize]
  gcongr

/-- The exact actual-payload parser has finite working alphabets and
one polynomial runtime for all source dimensions and all coordinates. -/
theorem parser_finiteTuringPolytime :
    FinitePolytime (fun a : Input => encode (words a)) encode answer := by
  apply FairDivision.FE.BoundedWordProgramTM2.finitePolytime_of_inputBaseSpec
    words id answer program extent 0
    (fun a => programCost a.market.agents (readHeight (bitSize (words a))))
    instructionPolynomial
  · exact source_spec
  · exact cost_le

end CommonDualFrameTM2
end FairDivision.FE.Hardness
