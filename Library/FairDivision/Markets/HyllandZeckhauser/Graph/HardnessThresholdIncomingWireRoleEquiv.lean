import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdIncomingWireRows

/-!
# Incoming-wire role set in the square threshold market

The high-target account uses the role predicate `wire u v`, whereas the
Claim 2 estimate uses the union of the actual wire-buyer fibers. This
module identifies those two finite populations, including a self-loop.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- An actual listed buyer lies on a wire entering `v` exactly when its
role is a wire with target `v`. -/
theorem mem_incomingWireBuyerSet_iff_wireRole (v : Fin n)
    (b : s.ListedBuyer G) :
    b ∈ s.incomingWireBuyerSet G v ↔
      ∃ u : Fin n, s.buyerRole G b = .wire u v := by
  classical
  constructor
  · intro hb
    obtain ⟨u, hu⟩ := (s.mem_incomingWireBuyerSet_iff G v b).mp hb
    unfold wireBuyerSet at hu
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨u.1, rfl⟩
  · rintro ⟨u, hrole⟩
    rcases b with ⟨source, t⟩
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with pair | t
    · rcases pair with ⟨a, edge⟩
      have hv : edge.1 = v := by
        have hh : BuyerRole.wire source edge.1 = BuyerRole.wire u v := by
          simpa [buyerRole] using hrole
        exact (BuyerRole.wire.inj hh).2
      let uv : G.inNeighbors v := ⟨source, by
        simpa [ThresholdGraph.inNeighbors, ThresholdGraph.outNeighbors, hv]
          using edge.2⟩
      have hedge : edge = incomingAsOutgoing G v uv := Subtype.ext hv
      apply (s.mem_incomingWireBuyerSet_iff G v _).mpr
      refine ⟨uv, ?_⟩
      unfold wireBuyerSet
      rw [← hedge]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    rcases t with a | t
    · simp [buyerRole] at hrole
    · simp [buyerRole] at hrole

/-- The square-indexed set used by Claim 2 has exactly the incoming-wire
role predicate used by the high-target account. -/
theorem mem_incomingWireBuyerSetFin_iff_wireRole (v : Fin n)
    (i : Fin (s.marketSize G)) :
    i ∈ s.buyerSetFin G (s.incomingWireBuyerSet G v) ↔
      ∃ u : Fin n,
        s.buyerRole G ((s.buyerEquivFin G).symm i) = .wire u v := by
  rw [s.mem_buyerSetFin_iff G (s.incomingWireBuyerSet G v) i]
  exact s.mem_incomingWireBuyerSet_iff_wireRole G v _

end ThresholdMarketScale
end FairDivision.FE.Hardness
