import FairDivision.Topology.EquivariantCarrier
import BalancedFairDivision.Addendum.ItemsThreeSlotCarrierModel
import FairDivision.Topology.ConstrainedNecklace.FullLabelFaces.Chains

/-! Apply the equivariant carrier filling to the equal-length cake slice. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeCarrierFilling

open FairDivision.Topology.EquivariantCarrier
open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Topology.ConstrainedNecklace.FullLabelFaces FairDivision.Topology.FiniteOrderComplex ItemsThreeSlotAction ItemsThreeSlotTarget

/-- The slice maps continuously and equivariantly into its ordered-rounding
carriers, given connectivity of each carrier. -/
theorem exists_carried_slot_rounding {n m : ℕ} (hn : 0 < n)
    (connected : ∀ F : AllowedFace n, NullConnectedSpace (n - 1) ↥(slotCarrier (m := m) F)) :
    ∃ round : C(↥(slice n), OrderPoint (SlotTarget n m)),
      (∀ x, round x ∈ slotCarrier (supportFace hn x)) ∧
      ∀ (perm : Equiv.Perm (Fin n)) (x : ↥(slice n)),
        round ⟨relabel perm x.val, relabel_mem_slice perm x.property⟩ =
          relabelSlotPoint perm (round x) := by
  let E := slotEquivariantCarrier n m
  have dim (F : Finset (AllowedFace n)) (hF : F ∈ E.complex) : F.card ≤ (n - 1) + 2 := by
    have le : F.card ≤ n := chain_card_le hn ⟨F, hF⟩
    omega
  have localConnected (F : Finset (AllowedFace n)) (hF : F ∈ E.complex) :
      NullConnectedSpace (n - 1) ↥(E.carrier F) := by
    change NullConnectedSpace (n - 1) ↥((slotEquivariantCarrier n m).carrier F)
    rw [slotEquivariantCarrier_value (m := m) ⟨F, hF⟩]
    exact connected _
  obtain ⟨f, hf⟩ := exists_carried_equivariant_map E (n - 1) dim localConnected
  let round : C(↥(slice n), OrderPoint (SlotTarget n m)) := f.comp (sliceToAllowedChains hn)
  refine ⟨round, ?_, ?_⟩
  · intro x
    let w := sliceToAllowedChains hn x
    let F : OrderFace (AllowedFace n) := ⟨finiteSimplexSupport w.val, w.property⟩
    have top : greatestSourceFace F = supportFace hn x := by
      apply le_antisymm
      · exact source_chain_le_supportFace hn x _ (greatestSourceFace_mem F)
      · exact le_greatestSourceFace F _ (supportFace_mem_source_chain hn x)
    have lands := hf.1 w
    change round x ∈ (slotEquivariantCarrier n m).carrier F.val at lands
    rwa [slotEquivariantCarrier_value (m := m) F, top] at lands
  · intro perm x
    let y : ↥(slice n) := ⟨relabel perm x.val, relabel_mem_slice perm x.property⟩
    have source : (sliceToAllowedChains hn y).val =
        simplexAction E.source perm (sliceToAllowedChains hn x).val := by
      apply Subtype.ext
      funext G
      obtain ⟨F, rfl⟩ := (relabelFace perm).surjective G
      calc
        (sliceToAllowedChains hn y).val.val (relabelFace perm F) =
            (sliceToAllowedChains hn x).val.val F := sliceToAllowedChains_relabel hn perm x F
        _ = (simplexAction E.source perm (sliceToAllowedChains hn x).val).val
            (relabelFace perm F) :=
          (simplexIndexHomeomorph_weight (relabelFace perm) (sliceToAllowedChains hn x).val F).symm
    exact hf.2 perm (sliceToAllowedChains hn x) (sliceToAllowedChains hn y) source

end FairDivision.BF.Addendum.ItemsThreeCarrierFilling
