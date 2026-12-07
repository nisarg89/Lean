import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneHighSlack

/-!
# Coarse low-price ceiling from the actual threshold-market counts

Claim 1 treats two cases. Near the floor switch `q ≤ r_F/2 + Δ` the
reference-price window gives a ceiling directly. Above that switch, positive
floor-buyer low slack makes their low expenditure small; approved budgets
then give the revenue inequality used below. This file proves the **counting
and arithmetic** consequence of that inequality with the actual low supply,
wire population, and lower-link count. The slack-to-revenue bridge remains a
separate source-market obligation.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Exact count arithmetic behind the above-switch low-price ceiling. The
`257` is the maximal lower-link population; the `64` is the surplus low
good supply. The multiplicative conclusion retains the paper's `O(1/K)`
scale once `ε` and `ζ` are given their final polynomially small values. -/
theorem hzLowRevenue_coarseCount
    (N b q ε ζ : ℝ)
    (hN : 0 ≤ N) (hb : 0 ≤ b) (hbhi : b ≤ 257)
    (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hrev : q * (N + 64) ≤ (N + b) * (1 + ε) + 1 + ζ) :
    N * (q - 1 - ε) ≤ 257 * (1 + ε) + 1 + ζ := by
  have hberr := mul_le_mul_of_nonneg_right hbhi hε
  nlinarith

/-- An explicit fixed coarse ceiling follows from the exact count when
`N ≥ 10000`, `ε ≤ 1/100`, and unapproved low expenditure `ζ ≤ 1`. -/
theorem hzLowRevenue_le_elevenTenths
    (N b q ε ζ : ℝ)
    (hN : 10000 ≤ N) (hb : 0 ≤ b) (hbhi : b ≤ 257)
    (hq : 0 ≤ q) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (hζ : ζ ≤ 1)
    (hrev : q * (N + 64) ≤ (N + b) * (1 + ε) + 1 + ζ) :
    q ≤ 11 / 10 := by
  have hbase := hzLowRevenue_coarseCount N b q ε ζ
    (by linarith) hb hbhi hq hε hrev
  by_cases hgap : 0 ≤ q - 1 - ε
  · have hNq : (10000 : ℝ) * (q - 1 - ε) ≤
        N * (q - 1 - ε) :=
      mul_le_mul_of_nonneg_right hN hgap
    nlinarith [hNq]
  · linarith

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual local wire population reaches the coarse-count threshold
at every admissible source vertex. -/
theorem floor_lowWirePopulation_ge_tenThousand
    (hG : G.IsAdmissible) (v : Fin n) :
    10000 ≤ s.wireMultiplicity * (G.outNeighbors v).card := by
  have ho : 1 ≤ (G.outNeighbors v).card := (hG.2.2 v).1
  have hko : s.k ≤ s.k * (G.outNeighbors v).card := by
    simpa using Nat.mul_le_mul_left s.k ho
  have hko' : 28032 ≤ s.k * (G.outNeighbors v).card :=
    s.k_lower.trans hko
  unfold wireMultiplicity
  rw [mul_assoc]
  omega

/-- Actual low-group supply and lower-link count specialize the generic
revenue calculation. The revenue premise is exactly what the remaining
positive-slack/approver decomposition must establish. -/
theorem floorLowPrice_le_elevenTenths_of_revenue
    (hG : G.IsAdmissible) (v : Fin n)
    (q ε ζ : ℝ) (hq : 0 ≤ q)
    (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (hζ : ζ ≤ 1)
    (hrev : q * (s.lowGoods (G.outNeighbors v).card : ℝ) ≤
      ((s.wireMultiplicity * (G.outNeighbors v).card : ℕ) : ℝ) *
          (1 + ε) +
        (s.lowerLinks (G.inNeighbors v).card : ℝ) * (1 + ε) +
        1 + ζ) :
    q ≤ 11 / 10 := by
  let o := (G.outNeighbors v).card
  let h := (G.inNeighbors v).card
  let N : ℝ := (s.wireMultiplicity * o : ℕ)
  let b : ℝ := s.lowerLinks h
  have hNnat := s.floor_lowWirePopulation_ge_tenThousand G hG v
  have hN : (10000 : ℝ) ≤ N := by
    dsimp only [N, o]
    exact_mod_cast hNnat
  have hb0 : 0 ≤ b := by positivity
  have hbhi : b ≤ 257 := by
    have hbnat : s.lowerLinks h ≤ 257 := by
      unfold lowerLinks
      omega
    dsimp only [b]
    exact_mod_cast hbnat
  have hgoods : (s.lowGoods o : ℝ) = N + 64 := by
    simp only [lowGoods, wireMultiplicity, N]
    push_cast
    ring
  have hrev' : q * (N + 64) ≤ (N + b) * (1 + ε) + 1 + ζ := by
    rw [← hgoods]
    dsimp only [N, b]
    nlinarith [hrev]
  exact hzLowRevenue_le_elevenTenths N b q ε ζ
    hN hb0 hbhi hq hε hεhi hζ hrev'

/-- The near-switch branch of Claim 1 also yields the same ceiling from
the already staged reference window. -/
theorem floorLowPrice_le_elevenTenths_of_nearSwitch
    (r q Δ : ℝ) (hr : r ≤ 21 / 10)
    (hΔ : Δ ≤ 1 / 20) (hq : q ≤ r / 2 + Δ) :
    q ≤ 11 / 10 := by
  linarith

end ThresholdMarketScale
end FairDivision.FE.Hardness
