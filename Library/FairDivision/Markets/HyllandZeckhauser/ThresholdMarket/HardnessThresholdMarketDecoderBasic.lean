import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketGroupPrice
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdSource

/-!
# The minimum-price threshold decoder for the three-value HZ market

This is the decoder used in the source paper's Lemma 4.20, specialized to
middle utility `a = 1/2`. The high-group price is read from the group-minimum
price vector, so it is the least reported price in that utility-identical
group. The two threshold implications are separate analytic obligations;
these definitions and elementary bounds do not assert them.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Clip a real value to the unit interval. -/
def clipUnit (t : ℝ) : ℝ := max 0 (min 1 t)

/-- Clipping always produces a valid threshold-game coordinate. -/
theorem clipUnit_bounds (t : ℝ) :
    0 ≤ clipUnit t ∧ clipUnit t ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

/-- A canonical member of vertex `v`'s nonempty high-good group. -/
def highGoodRepresentative (v : Fin n) : s.MarketGood G :=
  .inl ⟨v, .inr (.inr (.inl
    (⟨0, by norm_num [highGoods]⟩ : Fin s.highGoods)))⟩

/-- The high-group price after equalizing each utility-identical role to
its minimum reported price. This is precisely `p_v` in the source proof. -/
noncomputable def highGroupMinimumPrice (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℝ) (v : Fin n) : ℝ :=
  hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p
    ((s.goodEquivFin G hG) (s.highGoodRepresentative G v))

/-- The minimum-price decoder `clip ((p_v-L)/(U-L))` of the source paper.
The positive endpoint gap is a separate arithmetic fact to establish before
any division manipulation in the local price proof. -/
noncomputable def decodeThreshold (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℝ) (v : Fin n) : ℝ :=
  clipUnit ((s.highGroupMinimumPrice G hG p v -
    (s.lowerEndpoint : ℝ)) /
    ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)))

/-- The decoder's output satisfies the threshold game's range promise. -/
theorem decodeThreshold_bounds (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℝ) (v : Fin n) :
    0 ≤ s.decodeThreshold G hG p v ∧
      s.decodeThreshold G hG p v ≤ 1 := by
  exact clipUnit_bounds _

/-- Exact interface of the source paper's local Claim 3 at one root.
The mathematical task is to prove this property from the restricted HZ
relation and the explicit parameter bounds, not to assume it in a release
endpoint. -/
def LocalThresholdImplications (hG : G.IsAdmissible)
    (κ : ℝ) (p : Fin (s.marketSize G) → ℝ) (v : Fin n) : Prop :=
  ((1 / 2 : ℝ) + κ <
      ∑ u ∈ G.inNeighbors v, s.decodeThreshold G hG p u →
        s.decodeThreshold G hG p v ≤ κ) ∧
  (∑ u ∈ G.inNeighbors v, s.decodeThreshold G hG p u <
      (1 / 2 : ℝ) - κ →
        1 - κ ≤ s.decodeThreshold G hG p v)

/-- Once the two local implications have been proved at every root, the
original threshold-game answer follows by assembling the coordinates. -/
theorem thresholdSolution_of_localImplications (hG : G.IsAdmissible)
    (κ : ℝ) (p : Fin (s.marketSize G) → ℝ)
    (hlocal : ∀ v, s.LocalThresholdImplications G hG κ p v) :
    G.IsThresholdSolution κ (s.decodeThreshold G hG p) := by
  refine ⟨?_, ?_⟩
  · intro v
    exact s.decodeThreshold_bounds G hG p v
  · intro v
    exact hlocal v

end ThresholdMarketScale
end FairDivision.FE.Hardness
