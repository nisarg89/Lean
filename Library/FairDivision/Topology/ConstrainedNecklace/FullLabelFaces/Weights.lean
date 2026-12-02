import FairDivision.Topology.ConstrainedNecklace.Configuration
import FairDivision.Topology.NerveConnectivity.BarycentricInverseRelabel

/-! Inverse barycentric coordinates respect relabeling of necklace slots. -/

set_option autoImplicit false

namespace FairDivision.Topology.ConstrainedNecklace.FullLabelFaces

open FairDivision.Topology.NerveConnectivity
open FairDivision.Topology.NerveConnectivity.BarycentricInverseRelabel
open FairDivision.Topology.ConstrainedNecklace.Configuration

theorem inverse_weight_relabel {n : ℕ} (perm : Equiv.Perm (Fin n))
    (F : Finset (Vertex n)) (x : Weights n) :
    faceInverseWeight (F.map (vertexPerm perm).toEmbedding) (relabel perm x) =
      faceInverseWeight F x := by
  apply inverse_weight_map (vertexPerm perm) F x (relabel perm x)
  funext g
  change x.val ((vertexPerm perm).symm (vertexPerm perm g)) = x.val g
  rw [Equiv.symm_apply_apply]

end FairDivision.Topology.ConstrainedNecklace.FullLabelFaces
