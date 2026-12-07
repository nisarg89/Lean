import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketGuardedCompiledRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketWriterWordPolynomial

/-! Shared graph jobs and numeric word bounds for the market machines. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FairDivision.FE.Hardness.MarketGuardedGraphTM2

open Polynomial LiteralBitEmitterRAM

variable (s : ThresholdMarketScale)

structure Job where
  n : ℕ
  graph : ThresholdGraph n

def inputWords (j : Job) : List ℕ :=
  bitWords (thresholdGraphBits j.graph)

noncomputable def outputWords (j : Job) : List ℕ :=
  if hG : j.graph.IsAdmissible then
    bitWords (FairDivision.FE.rationalInstanceBits
      (s.marketValueFinOffset j.graph hG))
  else []

/-- Uniform polynomial word width for either market outcome. -/
noncomputable def wordPolynomial : Polynomial ℕ :=
  s.marketWriterWordPolynomial +
    C 20 * (X + 1) ^ 2 + C 20 +
    C (Lax109476Proofs.RamTransfer.layoutAllowance
      s.guardedPhysicalMarketLayout)

theorem wordPolynomial_eval (P : ℕ) :
    (wordPolynomial s).eval P =
      s.marketWriterInputWordLimit P + P + 10 +
        Lax109476Proofs.RamTransfer.layoutAllowance
          s.physicalMarketWriterLayout +
        20 * (P + 1) ^ 2 + 20 +
        Lax109476Proofs.RamTransfer.layoutAllowance
          s.guardedPhysicalMarketLayout := by
  simp only [wordPolynomial, s.marketWriterWordPolynomial_eval, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]

end FairDivision.FE.Hardness.MarketGuardedGraphTM2
