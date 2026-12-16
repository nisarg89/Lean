import SantaClaus.Algorithm.RootNetwork

/-! Net balances for the root's split vertices. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} (x : RootEdge s → ℚ)

def ownerIn (i : Agent s) : ℚ :=
  ∑ g : Good s, if s.M g = some i then x (.inr (.inr (.inl g))) else 0

def rootVisitWeight (i : Agent s) (g : Good s) : ℚ := x (.inr (.inl (i,g)))

theorem root_balance_agent (i : Agent s) :
    (rootNetwork s).netRat x (rootAgent s i) =
      x (.inl i) - (∑ g, rootVisitWeight x i g) + (ownerIn x i - x (rootExit s i)) := by
  have hm (g : Good s) : rootOwner s g = rootAgent s i ↔ s.M g = some i := by
    unfold rootOwner
    cases s.M g <;> simp [rootAgent]
  simp only [UnitNetwork.netRat, Fintype.sum_sum_type, Fintype.sum_prod_type,
    UnitNetwork.arrival, rootNetwork, rootSource, rootTarget, hm]
  simp [rootAgent, rootGood, mul_ite, Finset.sum_neg_distrib, rootVisitWeight, ownerIn, rootExit]
  ring

theorem root_balance_good (g : Good s) :
    (rootNetwork s).netRat x (rootGood s g) =
      (∑ i, rootVisitWeight x i g) - x (.inr (.inr (.inl g))) := by
  have hm (v : Good s) : rootOwner s v ≠ rootGood s g := by
    unfold rootOwner
    cases s.M v <;> simp [rootAgent, rootGood]
  simp only [UnitNetwork.netRat, Fintype.sum_sum_type, Fintype.sum_prod_type,
    UnitNetwork.arrival, rootNetwork, rootSource, rootTarget, hm]
  simp [rootAgent, rootGood, mul_ite, Finset.sum_neg_distrib, rootVisitWeight]
  ring

theorem root_balance_sink :
    (rootNetwork s).netRat x (some none) = ∑ i, x (rootExit s i) := by
  have hm (v : Good s) : rootOwner s v ≠ some none := by
    unfold rootOwner
    cases s.M v <;> simp [rootAgent]
  simp only [UnitNetwork.netRat, Fintype.sum_sum_type, Fintype.sum_prod_type,
    UnitNetwork.arrival, rootNetwork, rootSource, rootTarget, hm]
  simp [rootAgent, rootGood, rootExit]

end SantaClaus
