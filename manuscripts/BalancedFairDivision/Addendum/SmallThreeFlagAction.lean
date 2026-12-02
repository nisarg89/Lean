import BalancedFairDivision.Addendum.SmallAgentHallRows
import FairDivision.Topology.NerveConnectivity.FiniteFaceFiniteBoundary
import FairDivision.Topology.Volovikov.UniversalJoinRealization

/-! Position relabeling acts by homeomorphisms on the allocation flag. -/

set_option autoImplicit false
set_option linter.deprecated false

namespace FairDivision.BF.Addendum.SmallThreeFlagAction

open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open SmallAgentFlag SmallAgentHallMap

noncomputable def flagRelabel {n m : ℕ} (p : Equiv.Perm (Fin n)) :
    FlagPoint n m ≃ₜ FlagPoint n m := by
  classical
  refine realizationHomeomorphOfVertexEquiv (smallAllocationComplex n m) (smallAllocationComplex n m)
    (relabelAllocation p) ?_ ?_
  · intro F hF
    simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using (relabel_mem_complex p F).mpr hF
  · intro F hF
    change F.image (relabelAllocation p.symm) ∈ smallAllocationComplex n m
    simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using (relabel_mem_complex p.symm F).mpr hF

theorem flagRelabel_val {n m : ℕ} (p : Equiv.Perm (Fin n)) (x : FlagPoint n m) :
    (flagRelabel p x).val = relabelWeights p x.val := by
  apply Subtype.ext
  funext A
  obtain ⟨B, rfl⟩ := (relabelAllocation p).surjective A
  change (simplexIndexHomeomorph (relabelAllocation p) x.val).val (relabelAllocation p B) =
    x.val.val ((relabelAllocation p).symm (relabelAllocation p B))
  rw [Equiv.symm_apply_apply]
  exact simplexIndexHomeomorph_weight (relabelAllocation p) x.val B

theorem flagRelabel_support {n m : ℕ} (p : Equiv.Perm (Fin n)) (x : FlagPoint n m) :
    finiteSimplexSupport (flagRelabel p x).val =
      (finiteSimplexSupport x.val).map (relabelAllocation p).toEmbedding := by
  classical
  change finiteSimplexSupport (stdSimplex.map (relabelAllocation p) x.val) = _
  rw [Volovikov.finiteSimplexSupport_map_equiv, Finset.map_eq_image]
  simp only [Equiv.coe_toEmbedding]

noncomputable def flagAction (n m : ℕ) :
    Equiv.Perm (Fin n) →* (FlagPoint n m ≃ₜ FlagPoint n m) where
  toFun := flagRelabel
  map_one' := by
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change (flagRelabel 1 x).val = x.val
    rw [flagRelabel_val]
    rfl
  map_mul' p q := by
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change (flagRelabel (p * q) x).val = (flagRelabel p (flagRelabel q x)).val
    simp only [flagRelabel_val]
    rfl

theorem flagAction_apply {n m : ℕ} (p : Equiv.Perm (Fin n)) :
    flagAction n m p = flagRelabel p := rfl


end FairDivision.BF.Addendum.SmallThreeFlagAction
