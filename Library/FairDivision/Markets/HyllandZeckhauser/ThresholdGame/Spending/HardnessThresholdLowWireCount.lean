import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowApprovers

/-!
# Outgoing-wire population count for Claim 1 low revenue

The predicate-based source-wire set injects into the union of the actual
wire fibers, one for each outgoing edge. A union cardinal upper bound is
sufficient for low-good revenue; exact disjointness is unnecessary.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Every buyer whose role records a wire from `v` belongs to one of
`v`'s actual outgoing wire fibers. -/
theorem sourceWireBuyerSet_subset_fiberUnion (v : Fin n) :
    s.sourceWireBuyerSet G v ⊆
      (Finset.univ : Finset (G.outNeighbors v)).biUnion
        (s.wireBuyerSet G v) := by
  classical
  intro b hb
  obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hb).2
  rcases b with ⟨u, t⟩
  rcases t with a | t
  · simp [buyerRole] at hw
  rcases t with a | t
  · simp [buyerRole] at hw
  rcases t with a | t
  · simp [buyerRole] at hw
  rcases t with a | t
  · rcases a with ⟨a, target⟩
    have hrole : (BuyerRole.wire u target.1) = .wire v w := by
      simpa [buyerRole] using hw
    have huv : u = v := by
      exact (BuyerRole.wire.inj hrole).1
    subst u
    apply Finset.mem_biUnion.mpr
    refine ⟨target, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  rcases t with a | t
  · simp [buyerRole] at hw
  · simp [buyerRole] at hw

/-- The number of source-wire buyers is at most `K` times the outgoing
degree, independently of any endpoint prices. -/
theorem sourceWireBuyerSet_card_le (v : Fin n) :
    (s.sourceWireBuyerSet G v).card ≤
      s.wireMultiplicity * (G.outNeighbors v).card := by
  classical
  have hsub := s.sourceWireBuyerSet_subset_fiberUnion G v
  have hunion :
      ((Finset.univ : Finset (G.outNeighbors v)).biUnion
        (s.wireBuyerSet G v)).card ≤
      (Finset.univ : Finset (G.outNeighbors v)).card *
        s.wireMultiplicity := by
    apply Finset.card_biUnion_le_card_mul
    intro target _
    rw [s.wireBuyerSet_card G v target]
  calc
    (s.sourceWireBuyerSet G v).card ≤
        ((Finset.univ : Finset (G.outNeighbors v)).biUnion
          (s.wireBuyerSet G v)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (G.outNeighbors v)).card *
          s.wireMultiplicity := hunion
    _ = s.wireMultiplicity * (G.outNeighbors v).card := by
      simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_comm _ _

end ThresholdMarketScale
end FairDivision.FE.Hardness
