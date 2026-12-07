import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketWriterCostPolynomial
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Polynomial numeric width for the fixed graph-to-market RAM

The source graph has a dense adjacency word, so its vertex count is at
most the numeric input length. The physical word bound and every
zeroed workspace extent are consequently polynomial in that length.

-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Polynomial LiteralBitEmitterRAM MarketLocalCountExpr

variable (s : ThresholdMarketScale)

/-- Direct polynomial spelling of the source word bound, including the
outer length cell and the fixed compiler layout allowance. -/
noncomputable def marketWriterWordPolynomial : Polynomial ℕ :=
  let v := X
  let P := C s.perVertexBuyerBound
  C 4 * (v + 1) +
    (v * v + v + 1) + C 7 +
    C (uniformCountBound s) +
    v * P + (v * P) * (v * P) +
    C (s.wireMultiplicity * 2) +
    v + C (10 +
      Lax109476Proofs.RamTransfer.layoutAllowance
        (s.physicalMarketWriterLayout))

theorem marketWriterWordPolynomial_eval (L : ℕ) :
    (s.marketWriterWordPolynomial).eval L =
      s.marketWriterInputWordLimit L + L + 10 +
        Lax109476Proofs.RamTransfer.layoutAllowance
          (s.physicalMarketWriterLayout) := by
  simp only [marketWriterWordPolynomial, marketWriterInputWordLimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  omega

theorem marketWriter_required_width_le_polynomial
    {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible) :
    let x := bitWords (thresholdGraphBits G)
    Nat.size (s.marketWriterPhysicalWordBound G) +
      Lax109476Proofs.RamTransfer.layoutAllowance
        (s.physicalMarketWriterLayout) ≤
      (s.marketWriterWordPolynomial).eval
        (Lax759944.BinaryWordEncoding.bitSize x) := by
  let x := bitWords (thresholdGraphBits G)
  let L := x.length
  let P := Lax759944.BinaryWordEncoding.bitSize x
  have hword := s.marketWriterWordBound_le_inputLimit G hG
  have hsize : Nat.size
      (s.marketWriterPhysicalWordBound G) ≤
      s.marketWriterPhysicalWordBound G :=
    Lax109476Proofs.RationalSizeBounds.size_le_self _
  have hlen : L ≤ P :=
    Lax759944Proofs.Encoding.length_le_bitSize x
  have hmono :
      s.marketWriterInputWordLimit L ≤
        s.marketWriterInputWordLimit P :=
    s.marketWriterWordLimit_mono hlen
  have hlen' : (thresholdGraphBits G).length ≤ P := by
    simpa only [L, x, bitWords, List.length_map] using hlen
  have hword' : s.marketWriterWordBound G ≤ s.marketWriterInputWordLimit L := by
    simpa only [L, x, bitWords, List.length_map] using hword
  have hphysical : s.marketWriterPhysicalWordBound G ≤
      s.marketWriterInputWordLimit P + P + 10 :=
    Nat.add_le_add_right (Nat.add_le_add (hword'.trans hmono) hlen') 10
  change _ ≤ (s.marketWriterWordPolynomial).eval P
  rw [s.marketWriterWordPolynomial_eval]
  exact Nat.add_le_add_right (hsize.trans hphysical) _

theorem marketWriter_budget_large (P : ℕ) :
    P + 7 ≤
      (s.marketWriterWordPolynomial).eval P := by
  rw [s.marketWriterWordPolynomial_eval]
  dsimp [marketWriterInputWordLimit]
  omega

end ThresholdMarketScale
end FairDivision.FE.Hardness
