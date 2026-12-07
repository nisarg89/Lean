import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSource

/-!
# Raw Pure-Circuit incidence promise

DFHM's direct StrongSperner construction gives each wire one producing gate
but can reuse an input wire in several consuming gates. Its subsequent
fanout-reduction corollary yields the restricted one-producer/one-consumer
class used by FE's threshold bridge. These two promises must remain
separate until that reduction is implemented and proved.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The incidence promise of the raw DFHM StrongSperner construction. -/
def PureCircuit.ProducerWellFormed {n gates : ℕ}
    (C : PureCircuit n gates) : Prop :=
  (∀ g, (C.gate g).WellFormed) ∧
  (∀ v : Fin n, ∃! g : Fin gates, v ∈ (C.gate g).outputs)

/-- The degree-controlled restricted source class satisfies the raw
producer promise. The converse requires DFHM's fanout reduction. -/
theorem PureCircuit.producerWellFormed_of_wellFormed {n gates : ℕ}
    (C : PureCircuit n gates) (hC : C.WellFormed) :
    C.ProducerWellFormed := by
  exact ⟨hC.1, hC.2.1⟩

end FairDivision.FE.Hardness
