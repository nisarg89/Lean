import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketPolynomialReadCost
import Mathlib.Tactic

/-!
# Polynomial machine-word bound for the fixed FE market writer

The binary graph header needs one extra bit beyond the vertex count's
Mathlib binary representation. This grows linearly in the vertex count.
Adding the graph, market, and fixed-scale register bounds gives one
word limit for the whole program.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM MarketLocalCountExpr

/-- The next binary place is at most twice one plus the integer. -/
theorem two_pow_natSize_le_linear (n : ℕ) :
    2 ^ Nat.size n ≤ 2 * (n + 1) := by
  by_cases hn : n = 0
  · simp [hn]
  · have hs : 0 < Nat.size n :=
      Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlow : 2 ^ (Nat.size n - 1) ≤ n :=
      Nat.lt_size.mp (by omega)
    calc
      2 ^ Nat.size n = 2 ^ (Nat.size n - 1 + 1) := by
        congr 1
        omega
      _ = 2 ^ (Nat.size n - 1) * 2 := by
        rw [pow_succ]
      _ ≤ n * 2 := Nat.mul_le_mul_right 2 hlow
      _ ≤ 2 * (n + 1) := by omega

theorem two_pow_natSize_succ_le_linear (n : ℕ) :
    2 ^ (Nat.size n + 1) ≤ 4 * (n + 1) := by
  rw [pow_succ]
  have h := two_pow_natSize_le_linear n
  omega

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- One word bound, deliberately with slack so all machine operations
fit strictly below it. -/
def marketWriterWordBound : ℕ :=
  2 ^ (Nat.size n + 1) +
    (n * n + n + 1) + 7 +
    uniformCountBound s +
    s.marketSize G +
    s.marketSize G * s.marketSize G +
    s.wireMultiplicity * 2

theorem marketWriterWordBound_fits :
    2 ^ (Nat.size n + 1) <
      s.marketWriterWordBound G ∧
    n * n + n + 1 <
      s.marketWriterWordBound G ∧
    6 < s.marketWriterWordBound G ∧
    uniformCountBound s ≤
      s.marketWriterWordBound G ∧
    s.marketSize G < s.marketWriterWordBound G ∧
    s.marketSize G * s.marketSize G <
      s.marketWriterWordBound G ∧
    s.wireMultiplicity * 2 <
      s.marketWriterWordBound G := by
  unfold marketWriterWordBound
  have fits (a b c d e f : ℕ) :
      a < a + b + 7 + c + d + e + f ∧
      b < a + b + 7 + c + d + e + f ∧
      6 < a + b + 7 + c + d + e + f ∧
      c ≤ a + b + 7 + c + d + e + f ∧
      d < a + b + 7 + c + d + e + f ∧
      e < a + b + 7 + c + d + e + f ∧
      f < a + b + 7 + c + d + e + f := by
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  exact fits _ _ _ _ _ _

include hG in
/-- The chosen word limit is quadratic in graph size at fixed scale. -/
theorem marketWriterWordBound_le_polynomial :
    s.marketWriterWordBound G ≤
      4 * (n + 1) +
      (n * n + n + 1) + 7 +
      uniformCountBound s +
      (n * s.perVertexBuyerBound) +
      (n * s.perVertexBuyerBound) *
        (n * s.perVertexBuyerBound) +
      s.wireMultiplicity * 2 := by
  have hbinary := two_pow_natSize_succ_le_linear n
  have hmarket : s.marketSize G ≤
      n * s.perVertexBuyerBound :=
    s.marketSize_le_linear G hG
  have hsquare :
      s.marketSize G * s.marketSize G ≤
        (n * s.perVertexBuyerBound) *
          (n * s.perVertexBuyerBound) :=
    Nat.mul_le_mul hmarket hmarket
  unfold marketWriterWordBound
  omega

theorem marketReductionProgram_bounded_spec
    (tail : List ℕ) :
    Spec (s.marketWriterWordBound G)
      (fun σ =>
        σ.inp = bitWords (thresholdGraphBits G) ++ tail ∧
        s.GraphWordWorkspace G σ)
      s.marketReductionProgram
      (fun σ τ =>
        τ.inp = tail ∧
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      (s.marketWriterPolynomialCost (n := n)) := by
  rcases s.marketWriterWordBound_fits G with
    ⟨hbinary, hgraph, h6, huniform,
      hmarket, hsquare, hwire⟩
  exact s.marketReductionProgram_polynomial_spec G hG
    (s.marketWriterWordBound G)
    hbinary hgraph h6 huniform hmarket
    hsquare hwire tail

end ThresholdMarketScale
end FairDivision.FE.Hardness
