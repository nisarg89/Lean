import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketCounts

/-!
# Linear market size for the fixed threshold-source scale

Every admissible threshold graph has outdegree at most two. Once the
manuscript's scale parameters are fixed constants, the explicit buyer and
good tables therefore have length linear in the number of source vertices.
This is an output-size bound, not a certificate for the running time of
the market-table serializer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- A uniform per-vertex buyer bound for indegree and outdegree at most two.
The large coefficient comes from the two reference-anchor populations. -/
def perVertexBuyerBound (s : ThresholdMarketScale) : ℕ :=
  257 + 8 * s.k + 112 * s.k + 24 * s.k +
    (112 * s.k + 1) * s.r * (160000 * s.k) +
    (8 * s.k + 1) * s.r * (160000 * s.k)

theorem listedBuyersAt_le_perVertexBuyerBound
    (s : ThresholdMarketScale) (h o : ℕ) (ho : o ≤ 2) :
    s.listedBuyersAt h o ≤ s.perVertexBuyerBound := by
  have hlow : s.lowerLinks h ≤ 257 := by
    unfold lowerLinks
    omega
  have hupperBase : 4 * s.k * o ≤ 8 * s.k := by
    calc
      4 * s.k * o ≤ 4 * s.k * 2 :=
        Nat.mul_le_mul_left (4 * s.k) ho
      _ = 8 * s.k := by ring
  have hupper : s.upperBuyers o ≤ 8 * s.k := by
    unfold upperBuyers
    omega
  have hfloorBase : 56 * s.k * o ≤ 112 * s.k := by
    calc
      56 * s.k * o ≤ 56 * s.k * 2 :=
        Nat.mul_le_mul_left (56 * s.k) ho
      _ = 112 * s.k := by ring
  have hfloor : s.floorBuyers o ≤ 112 * s.k := by
    unfold floorBuyers
    omega
  have hwire : s.wireMultiplicity * o ≤ 24 * s.k := by
    unfold wireMultiplicity
    calc
      12 * s.k * o ≤ 12 * s.k * 2 :=
        Nat.mul_le_mul_left (12 * s.k) ho
      _ = 24 * s.k := by ring
  have hfloorAnchor :
      s.floorAnchors o ≤
        (112 * s.k + 1) * s.r * (160000 * s.k) := by
    unfold floorAnchors
    calc
      (s.floorBuyers o + 1) * s.r *
          (160000 * s.k - 30000) ≤
        (112 * s.k + 1) * s.r *
          (160000 * s.k - 30000) := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_right
            omega
      _ ≤ (112 * s.k + 1) * s.r * (160000 * s.k) :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hupperAnchor :
      s.upperAnchors o ≤
        (8 * s.k + 1) * s.r * (160000 * s.k) := by
    unfold upperAnchors
    calc
      (s.upperBuyers o + 1) * s.r *
          (160000 * s.k - 10000) ≤
        (8 * s.k + 1) * s.r *
          (160000 * s.k - 10000) := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_right
            omega
      _ ≤ (8 * s.k + 1) * s.r * (160000 * s.k) :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  unfold listedBuyersAt perVertexBuyerBound
  omega

/-- The finite square market has at most a constant number of rows per
source vertex when the scale is fixed. -/
theorem marketSize_le_linear {n : ℕ}
    (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (hG : G.IsAdmissible) :
    s.totalListedBuyers G ≤ n * s.perVertexBuyerBound := by
  have hout : ∀ v : Fin n, (G.outNeighbors v).card ≤ 2 :=
    fun v => (hG.2.2 v).2
  calc
    s.totalListedBuyers G =
        ∑ v : Fin n,
          s.listedBuyersAt (G.inNeighbors v).card
            (G.outNeighbors v).card := rfl
    _ ≤ ∑ _v : Fin n, s.perVertexBuyerBound := by
      apply Finset.sum_le_sum
      intro v _
      exact s.listedBuyersAt_le_perVertexBuyerBound
        _ _ (hout v)
    _ = n * s.perVertexBuyerBound := by simp [mul_comm]

end ThresholdMarketScale
end FairDivision.FE.Hardness
