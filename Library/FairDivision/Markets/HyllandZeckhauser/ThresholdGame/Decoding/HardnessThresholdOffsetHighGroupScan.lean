import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetPriceDecoder
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRoleMembership

/-!
# Fixed-size high-good groups for the FE answer decoder

The manuscript uses the minimum price in each high-good group. In the
explicitly indexed market, the fiber of the high role at vertex `v` is
exactly the image of that vertex's 32 high goods. A decoder therefore needs
only 32 price inspections per source vertex, independent of the much larger
market size. This fact is used by the eventual costed RAM scan.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- The offset indices of one named high-good population. -/
def highGoodOffsetSet (v : Fin n) :
    Finset (Fin (s.marketSize G)) :=
  (s.highGoodSet G v).image (s.goodOffsetEquiv G hG)

/-- The price decoder's tag fiber is exactly the 32 named high goods.
There are no balancing goods or high goods of other vertices in it. -/
theorem highGoodOffsetSet_eq_groupFiber (v : Fin n) :
    s.highGoodOffsetSet G hG v =
      hzGoodGroup (s.marketGoodGroupTagOffset G hG)
        ((s.goodOffsetEquiv G hG)
          (s.highGoodRepresentative G v)) := by
  ext j
  constructor
  · intro hj
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hj
    have hrole : s.goodRole G g = .high v :=
      (s.mem_highGoodSet_iff_goodRole G v g).1 hg
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [marketGoodGroupTagOffset, Equiv.symm_apply_apply]
    change s.goodRole G g = .high v
    exact hrole
  · intro hj
    have hrole : s.goodRole G
        ((s.goodOffsetEquiv G hG).symm j) = .high v := by
      have htag := (Finset.mem_filter.mp hj).2
      simp only [marketGoodGroupTagOffset, Equiv.symm_apply_apply] at htag
      change s.goodRole G ((s.goodOffsetEquiv G hG).symm j) = .high v at htag
      exact htag
    have hg : (s.goodOffsetEquiv G hG).symm j ∈
        s.highGoodSet G v :=
      (s.mem_highGoodSet_iff_goodRole G v _).2 hrole
    exact Finset.mem_image.mpr
      ⟨(s.goodOffsetEquiv G hG).symm j,
        hg, by simp⟩

/-- Each source vertex contributes exactly 32 price candidates to the
minimum-price scan. -/
theorem highGoodOffsetSet_card (v : Fin n) :
    (s.highGoodOffsetSet G hG v).card = 32 := by
  unfold highGoodOffsetSet
  rw [Finset.card_image_of_injective]
  · simpa [highGoods] using s.highGoodSet_card G v
  · exact (s.goodOffsetEquiv G hG).injective

/-- Counting the exact number of candidate price inspections over all
source vertices gives a linear bound with coefficient 32. -/
theorem highGoodPriceProbeCount :
    (∑ v : Fin n, (s.highGoodOffsetSet G hG v).card) = 32 * n := by
  simp [s.highGoodOffsetSet_card G, Nat.mul_comm]

/-- The mathematical finite minimum used by the reduction is exactly the
minimum over the explicit 32-good offset block. -/
theorem highGroupMinimumPriceOffsetRat_eq_highGoodOffsetSet
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) :
    s.highGroupMinimumPriceOffsetRat G hG p v =
      (s.highGoodOffsetSet G hG v).inf'
        (by
          unfold highGoodOffsetSet
          exact (show (s.highGoodSet G v).Nonempty from
            ⟨s.highGoodRepresentative G v,
              by simp [highGoodSet,
                highGoodRepresentative]⟩).image (s.goodOffsetEquiv G hG)) p := by
  exact Finset.inf'_congr
    (hzGoodGroup_nonempty (s.marketGoodGroupTagOffset G hG)
      ((s.goodOffsetEquiv G hG) (s.highGoodRepresentative G v)))
    (s.highGoodOffsetSet_eq_groupFiber G hG v).symm
    (fun _ _ => rfl)

end ThresholdMarketScale
end FairDivision.FE.Hardness
