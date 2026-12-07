import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdIncomingWireRows
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireHighNumerics

/-!
# Incoming-wire high expenditure in the actual threshold market

The numerical `≤9` estimate is transported to the square-indexed
population of all wires entering a fixed graph vertex. Its rowwise spending
premise is the precise remaining bridge from the two feasible benchmarks,
the wire utility identity, restricted HZ best response, and row budget.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- A uniform wire-row spending estimate on the actual incoming population
implies the manuscript's total `≤9` bound. The `24k` count is derived from
graph admissibility and the exact wire multiplicity. -/
theorem incomingWireHighExpenditure_le_nine
    (hG : G.IsAdmissible) (v : Fin n)
    (ε δ : ℝ) (hε : 0 ≤ ε)
    (hδ : δ = 3 / (16 * (s.k : ℝ)))
    (hsmall : (s.k : ℝ) * ε ≤ 1 / 2000)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hrow : ∀ i ∈ s.buyerSetFin G (s.incomingWireBuyerSet G v),
      (∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
        p g * x i g) ≤ (3 / 2) * δ + 99 * ε) :
    (∑ i ∈ s.buyerSetFin G (s.incomingWireBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
        p g * x i g) ≤ 9 := by
  have hkNat : 0 < s.k :=
    lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower
  have hk : 0 < (s.k : ℝ) := by exact_mod_cast hkNat
  have hcountNat := s.incomingWireBuyerSetFin_card_le G hG v
  have hcount :
      ((s.buyerSetFin G (s.incomingWireBuyerSet G v)).card : ℝ) ≤
        24 * (s.k : ℝ) := by exact_mod_cast hcountNat
  exact hzIncomingWireHighSpend_le_nine
    (s.k : ℝ) ε δ
    (s.buyerSetFin G (s.incomingWireBuyerSet G v))
    (fun i => ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
      p g * x i g)
    hk hε hδ hcount hsmall hrow

end ThresholdMarketScale
end FairDivision.FE.Hardness
