import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdSource

/-!
# Fixed-utility threshold-market counts for FE Section 4

These are the market family's source-level multiplicities when the shared
nonzero utility is `a=1/2`. Writing `K=12k` and `τ=1/(20000r)` keeps both
parameters adjustable for the later approximate-robustness theorem, while
making each ceiling in the manuscript's exact construction an integer.
The equalities to the manuscript's rational/ceiling formulas, positivity,
balancing-goods inequality, and market/decoder theorems are separate proof
obligations. No theorem in this file claims those facts.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The arithmetic scale must reach the manuscript's exact-analysis lower
bound; the eventual approximate theorem may require a larger scale. -/
structure ThresholdMarketScale where
  k : ℕ
  r : ℕ
  k_lower : 28032 ≤ k
  r_positive : 0 < r

namespace ThresholdMarketScale

/-- Number of buyers per directed wire; this is a multiple of twelve. -/
def wireMultiplicity (s : ThresholdMarketScale) : ℕ := 12 * s.k

/-- Relative reference tolerance; a later theorem may require a larger `r`. -/
def relativeTolerance (s : ThresholdMarketScale) : ℚ :=
  1 / (20000 * (s.r : ℚ))

/-- Endpoints for the high-group price interval. -/
def lowerEndpoint (s : ThresholdMarketScale) : ℚ :=
  4 - 3 / (4 * (s.k : ℚ))

def upperEndpoint (s : ThresholdMarketScale) : ℚ :=
  4 - 1 / (4 * (s.k : ℚ))

/-- Tolerance in the high-group price interval. -/
def referenceTolerance (s : ThresholdMarketScale) : ℚ :=
  1 / (40000 * (s.k : ℚ) * (s.r : ℚ))

/-- Lower-link buyers at a vertex of incoming degree `h`. -/
def lowerLinks (_s : ThresholdMarketScale) (h : ℕ) : ℕ :=
  257 - 3 * h

/-- Upper buyers at a vertex of outgoing degree `o`. -/
def upperBuyers (s : ThresholdMarketScale) (o : ℕ) : ℕ :=
  4 * s.k * o - 256

/-- Low, middle, and high target goods at a vertex. -/
def lowGoods (s : ThresholdMarketScale) (o : ℕ) : ℕ :=
  12 * s.k * o + 64

def middleGoods (s : ThresholdMarketScale) (o : ℕ) : ℕ :=
  2 * s.k * o - 96

def highGoods (_s : ThresholdMarketScale) : ℕ := 32

/-- Floor buyers, with `θ=1/4` in the manuscript. -/
def floorBuyers (s : ThresholdMarketScale) (o : ℕ) : ℕ :=
  56 * s.k * o - 127

/-- Floor reference goods and their anchor buyers. -/
def floorReferenceGoods (s : ThresholdMarketScale) (o : ℕ) : ℕ :=
  (s.floorBuyers o + 1) * 80000 * s.k * s.r

def floorAnchors (s : ThresholdMarketScale) (o : ℕ) : ℕ :=
  (s.floorBuyers o + 1) * s.r * (160000 * s.k - 30000)

/-- Upper reference goods and their anchor buyers. -/
def upperReferenceGoods (s : ThresholdMarketScale) (o : ℕ) : ℕ :=
  (s.upperBuyers o + 1) * 80000 * s.k * s.r

def upperAnchors (s : ThresholdMarketScale) (o : ℕ) : ℕ :=
  (s.upperBuyers o + 1) * s.r * (160000 * s.k - 10000)


/-- The specialized wire population is above the manuscript's 64-agent
minimum on every directed edge. -/
theorem wireMultiplicity_ge_sixtyFour (s : ThresholdMarketScale) :
    64 ≤ s.wireMultiplicity := by
  have hk := s.k_lower
  unfold wireMultiplicity
  omega

/-- Each lower-link population is nonempty, even at maximal indegree two. -/
theorem lowerLinks_ge_twoHundredFiftyOne (s : ThresholdMarketScale)
    (h : ℕ) (hh : h ≤ 2) : 251 ≤ s.lowerLinks h := by
  unfold lowerLinks
  omega

/-- Every source vertex has positive outdegree, so its upper population is
well above the 64-agent bound used in the market-class promise. -/
theorem upperBuyers_ge_sixtyFour (s : ThresholdMarketScale)
    (o : ℕ) (ho : 1 ≤ o) : 64 ≤ s.upperBuyers o := by
  have hko : 28032 ≤ s.k * o := by
    apply s.k_lower.trans
    simpa using Nat.mul_le_mul_left s.k ho
  unfold upperBuyers
  simp only [mul_assoc]
  omega

/-- At `a = 1/2`, the floor population exceeds four times the combined
low and middle supply by exactly one, as in manuscript Lemma 4.17. -/
theorem floorBuyers_eq_four_supply_add_one (s : ThresholdMarketScale)
    (o : ℕ) (ho : 1 ≤ o) :
    s.floorBuyers o = 4 * (s.lowGoods o + s.middleGoods o) + 1 := by
  have hko : 28032 ≤ s.k * o := by
    apply s.k_lower.trans
    simpa using Nat.mul_le_mul_left s.k ho
  unfold floorBuyers lowGoods middleGoods
  simp only [mul_assoc]
  omega

/-- Floor reference anchor populations are positive, so their supply
ratios are meaningful. -/
theorem floorAnchors_pos (s : ThresholdMarketScale) (o : ℕ) :
    0 < s.floorAnchors o := by
  have hk := s.k_lower
  have hr := s.r_positive
  have hden : 0 < 160000 * s.k - 30000 := by omega
  unfold floorAnchors
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hr) hden

/-- Upper reference anchor populations are positive as well. -/
theorem upperAnchors_pos (s : ThresholdMarketScale) (o : ℕ) :
    0 < s.upperAnchors o := by
  have hk := s.k_lower
  have hr := s.r_positive
  have hden : 0 < 160000 * s.k - 10000 := by omega
  unfold upperAnchors
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hr) hden

/-- The floor reference supply is at most two thirds of its anchor
population, stated without division so it is directly reusable over `ℕ`. -/
theorem floorReferenceGoods_three_le_two_anchors
    (s : ThresholdMarketScale) (o : ℕ) :
    3 * s.floorReferenceGoods o ≤ 2 * s.floorAnchors o := by
  have hk := s.k_lower
  have hbase : 3 * (80000 * s.k) ≤
      2 * (160000 * s.k - 30000) := by
    omega
  have hfactor := Nat.mul_le_mul_left
    ((s.floorBuyers o + 1) * s.r) hbase
  calc
    3 * s.floorReferenceGoods o =
        ((s.floorBuyers o + 1) * s.r) * (3 * (80000 * s.k)) := by
      unfold floorReferenceGoods
      ring
    _ ≤ ((s.floorBuyers o + 1) * s.r) *
        (2 * (160000 * s.k - 30000)) := hfactor
    _ = 2 * s.floorAnchors o := by
      unfold floorAnchors
      ring

/-- The same two-thirds bound holds for every upper reference group. -/
theorem upperReferenceGoods_three_le_two_anchors
    (s : ThresholdMarketScale) (o : ℕ) :
    3 * s.upperReferenceGoods o ≤ 2 * s.upperAnchors o := by
  have hk := s.k_lower
  have hbase : 3 * (80000 * s.k) ≤
      2 * (160000 * s.k - 10000) := by
    omega
  have hfactor := Nat.mul_le_mul_left
    ((s.upperBuyers o + 1) * s.r) hbase
  calc
    3 * s.upperReferenceGoods o =
        ((s.upperBuyers o + 1) * s.r) * (3 * (80000 * s.k)) := by
      unfold upperReferenceGoods
      ring
    _ ≤ ((s.upperBuyers o + 1) * s.r) *
        (2 * (160000 * s.k - 10000)) := hfactor
    _ = 2 * s.upperAnchors o := by
      unfold upperAnchors
      ring

/-- Number of listed market buyers charged to one graph vertex. Wire
buyers are charged to their tail, so each directed edge is counted once. -/
def listedBuyersAt (s : ThresholdMarketScale) (h o : ℕ) : ℕ :=
  s.lowerLinks h + s.upperBuyers o + s.floorBuyers o +
    s.wireMultiplicity * o + s.floorAnchors o + s.upperAnchors o

/-- Number of listed goods charged to one graph vertex, before adding goods
valued zero by everyone to balance the market. -/
def listedGoodsAt (s : ThresholdMarketScale) (o : ℕ) : ℕ :=
  s.lowGoods o + s.middleGoods o + s.highGoods +
    s.floorReferenceGoods o + s.upperReferenceGoods o

/-- The listed groups leave a nonnegative number of balancing goods at
any vertex with the source graph's indegree/outdegree promises. -/
theorem listedGoodsAt_le_listedBuyersAt
    (s : ThresholdMarketScale) (h o : ℕ)
    (hh : h ≤ 2) (ho : 1 ≤ o) :
    s.listedGoodsAt o ≤ s.listedBuyersAt h o := by
  have hko : 28032 ≤ s.k * o := by
    apply s.k_lower.trans
    simpa using Nat.mul_le_mul_left s.k ho
  have hbase :
      s.lowGoods o + s.middleGoods o + s.highGoods ≤
      s.lowerLinks h + s.upperBuyers o + s.floorBuyers o +
        s.wireMultiplicity * o := by
    unfold lowGoods middleGoods highGoods lowerLinks upperBuyers
      floorBuyers wireMultiplicity
    simp only [mul_assoc]
    omega
  have hfloor : s.floorReferenceGoods o ≤ s.floorAnchors o := by
    have hratio := s.floorReferenceGoods_three_le_two_anchors o
    omega
  have hupper : s.upperReferenceGoods o ≤ s.upperAnchors o := by
    have hratio := s.upperReferenceGoods_three_le_two_anchors o
    omega
  unfold listedGoodsAt listedBuyersAt
  omega

/-- Total listed buyers in the threshold-market expansion of a graph. -/
def totalListedBuyers {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) : ℕ :=
  ∑ v : Fin n,
    s.listedBuyersAt (G.inNeighbors v).card (G.outNeighbors v).card

/-- Total listed goods, before the universally worthless balancing goods. -/
def totalListedGoods {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) : ℕ :=
  ∑ v : Fin n, s.listedGoodsAt (G.outNeighbors v).card

/-- The manuscript's balancing-good count, assigned zero utility by every
buyer in the eventual explicit utility table. -/
def balancingGoodsCount {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) : ℕ :=
  s.totalListedBuyers G - s.totalListedGoods G

/-- The explicit local surplus sums to a nonnegative global surplus. -/
theorem totalListedGoods_le_totalListedBuyers {n : ℕ}
    (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (hG : G.IsAdmissible) :
    s.totalListedGoods G ≤ s.totalListedBuyers G := by
  rcases hG with ⟨_, hin, hout⟩
  unfold totalListedGoods totalListedBuyers
  apply Finset.sum_le_sum
  intro v _
  exact s.listedGoodsAt_le_listedBuyersAt
    (G.inNeighbors v).card (G.outNeighbors v).card
    (hin v) (hout v).1

/-- Adding precisely this many zero-valued goods makes the number of goods
equal the number of buyers. -/
theorem listedGoods_add_balancing_eq_buyers {n : ℕ}
    (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (hG : G.IsAdmissible) :
    s.totalListedGoods G + s.balancingGoodsCount G =
      s.totalListedBuyers G := by
  have hle := s.totalListedGoods_le_totalListedBuyers G hG
  unfold balancingGoodsCount
  omega

end ThresholdMarketScale

/-- One concrete market scale satisfying all arithmetic lower bounds
used by the Section 4 market proof. -/
def claimThreeReleaseScale : ThresholdMarketScale where
  k := 28032
  r := 1000
  k_lower := le_rfl
  r_positive := by decide

/-- The fixed scale has the reference multiplier required by the
numerical Claim 3 hierarchy. -/
theorem claimThreeReleaseScale_referenceMultiplier :
    1000 ≤ claimThreeReleaseScale.r := by decide

end FairDivision.FE.Hardness
