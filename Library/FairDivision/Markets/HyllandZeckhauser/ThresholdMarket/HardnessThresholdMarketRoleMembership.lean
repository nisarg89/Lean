import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRoleSets

/-!
# Named good groups and role tags in the threshold source market

These finite-set characterizations connect the concrete good populations to
the utility lookup, which is phrased in terms of a good's role. They are the
set-theoretic bridge for the FE reference and three buyer-class promises.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The low goods at a vertex are exactly those with the low role tag. -/
theorem mem_lowGoodSet_iff_goodRole (v : Fin n)
    (g : s.MarketGood G) :
    g ∈ s.lowGoodSet G v ↔ s.goodRole G g = .low v := by
  classical
  constructor
  · intro hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    rfl
  · intro hrole
    cases g with
    | inr j => simp [goodRole] at hrole
    | inl g =>
        rcases g with ⟨w, t⟩
        rcases t with a | t
        · have hw : w = v := by simpa [goodRole] using hrole
          subst w
          exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
        rcases t with a | t
        · simp [goodRole] at hrole
        rcases t with a | t
        · simp [goodRole] at hrole
        rcases t with a | t
        · simp [goodRole] at hrole
        · simp [goodRole] at hrole

/-- The middle goods at a vertex are exactly those with the middle role tag. -/
theorem mem_middleGoodSet_iff_goodRole (v : Fin n)
    (g : s.MarketGood G) :
    g ∈ s.middleGoodSet G v ↔ s.goodRole G g = .middle v := by
  classical
  constructor
  · intro hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    rfl
  · intro hrole
    cases g with
    | inr j => simp [goodRole] at hrole
    | inl g =>
        rcases g with ⟨w, t⟩
        rcases t with a | t
        · simp [goodRole] at hrole
        rcases t with a | t
        · have hw : w = v := by simpa [goodRole] using hrole
          subst w
          exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
        rcases t with a | t
        · simp [goodRole] at hrole
        rcases t with a | t
        · simp [goodRole] at hrole
        · simp [goodRole] at hrole

/-- The floor-reference goods are exactly those with this role tag. -/
theorem mem_floorReferenceGoodSet_iff_goodRole (v : Fin n)
    (g : s.MarketGood G) :
    g ∈ s.floorReferenceGoodSet G v ↔
      s.goodRole G g = .floorReference v := by
  classical
  constructor
  · intro hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    rfl
  · intro hrole
    cases g with
    | inr j => simp [goodRole] at hrole
    | inl g =>
        rcases g with ⟨w, t⟩
        rcases t with a | t
        · simp [goodRole] at hrole
        rcases t with a | t
        · simp [goodRole] at hrole
        rcases t with a | t
        · simp [goodRole] at hrole
        rcases t with a | t
        · have hw : w = v := by simpa [goodRole] using hrole
          subst w
          exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
        · simp [goodRole] at hrole

/-- The upper-reference goods are exactly those with this role tag. -/
theorem mem_upperReferenceGoodSet_iff_goodRole (v : Fin n)
    (g : s.MarketGood G) :
    g ∈ s.upperReferenceGoodSet G v ↔
      s.goodRole G g = .upperReference v := by
  classical
  constructor
  · intro hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    rfl
  · intro hrole
    cases g with
    | inr j => simp [goodRole] at hrole
    | inl g =>
        rcases g with ⟨w, t⟩
        rcases t with a | t
        · simp [goodRole] at hrole
        rcases t with a | t
        · simp [goodRole] at hrole
        rcases t with a | t
        · simp [goodRole] at hrole
        rcases t with a | t
        · simp [goodRole] at hrole
        · have hw : w = v := by simpa [goodRole] using hrole
          subst w
          exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩

/-- The high goods at a vertex are exactly those with the high role tag. -/
theorem mem_highGoodSet_iff_goodRole (v : Fin n)
    (g : s.MarketGood G) :
    g ∈ s.highGoodSet G v ↔ s.goodRole G g = .high v := by
  classical
  constructor
  · intro hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    rfl
  · intro hrole
    cases g with
    | inr j => simp [goodRole] at hrole
    | inl g =>
        rcases g with ⟨w, t⟩
        rcases t with a | t
        · simp [goodRole] at hrole
        rcases t with a | t
        · simp [goodRole] at hrole
        rcases t with a | t
        · have hw : w = v := by simpa [goodRole] using hrole
          subst w
          exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
        rcases t with a | t
        · simp [goodRole] at hrole
        · simp [goodRole] at hrole

/-- The two nonreference floor-target groups at one vertex. -/
def lowMiddleGoodSet (v : Fin n) : Finset (s.MarketGood G) :=
  s.lowGoodSet G v ∪ s.middleGoodSet G v

/-- Membership in the combined floor-target group is a role test. -/
theorem mem_lowMiddleGoodSet_iff_goodRole (v : Fin n)
    (g : s.MarketGood G) :
    g ∈ s.lowMiddleGoodSet G v ↔
      s.goodRole G g = .low v ∨ s.goodRole G g = .middle v := by
  simp only [lowMiddleGoodSet, Finset.mem_union,
    s.mem_lowGoodSet_iff_goodRole G v g,
    s.mem_middleGoodSet_iff_goodRole G v g]

/-- Low and middle groups are disjoint because their role tags differ. -/
theorem lowGoodSet_disjoint_middleGoodSet (v : Fin n) :
    Disjoint (s.lowGoodSet G v) (s.middleGoodSet G v) := by
  apply Finset.disjoint_left.mpr
  intro g hlow hmiddle
  have hlow' := (s.mem_lowGoodSet_iff_goodRole G v g).mp hlow
  have hmiddle' := (s.mem_middleGoodSet_iff_goodRole G v g).mp hmiddle
  rw [hlow'] at hmiddle'
  cases hmiddle'

/-- The combined floor-target supply is exactly low plus middle supply. -/
theorem lowMiddleGoodSet_card (v : Fin n) :
    (s.lowMiddleGoodSet G v).card =
      s.lowGoods (G.outNeighbors v).card +
        s.middleGoods (G.outNeighbors v).card := by
  unfold lowMiddleGoodSet
  rw [Finset.card_union_of_disjoint
    (s.lowGoodSet_disjoint_middleGoodSet G v),
    s.lowGoodSet_card G v, s.middleGoodSet_card G v]

end ThresholdMarketScale
end FairDivision.FE.Hardness
