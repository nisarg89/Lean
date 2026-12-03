import EF1FPO.StronglyPolynomial.Eliminate
import EF1FPO.StronglyPolynomial.Deletion

/-! Deleting a non-price-attaining entry preserves the ceiling weights. -/

set_option autoImplicit false

namespace EF1FPO.V5Eliminate

theorem deletionSound (I : Instance) : DeletionSound I := by
  intro s p w hw hmiss
  let J := working I s
  let K := working I (s.erase p)
  let D := J.deleteEntry p.1 p.2
  obtain ⟨hgreat, hprice, _, _⟩ := J.deleteEntry_greatest p.1 p.2 I.cap w hw hmiss
  let Table := {q : I.Agent → I.Good → ℚ // ∀ i g, 0 ≤ q i g}
  let ofTable (q : Table) : Instance := ⟨I.n, I.m, I.hn, q.1, q.2⟩
  let masked : Table := ⟨K.v, K.nonneg⟩
  let deleted : Table := ⟨D.v, D.nonneg⟩
  have ht : masked = deleted := by
    apply Subtype.ext
    funext i g
    exact working_erase_value I s p i g
  -- Rewriting just the table fixes the index types throughout the transport.
  let Sound (q : Table) : Prop :=
    (ofTable q).IsGreatestFeasible I.cap w ∧
      ∀ g : I.Good, (ofTable q).price w g = J.price w g
  change Sound masked
  rw [ht]
  exact ⟨hgreat, hprice⟩

end EF1FPO.V5Eliminate
