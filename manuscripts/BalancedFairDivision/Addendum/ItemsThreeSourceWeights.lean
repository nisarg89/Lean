import BalancedFairDivision.Addendum.CakeFavoriteSource
import FairDivision.Topology.NerveConnectivity.BarycentricInverseWeight

/-! Reindex the released barycentric inverse coordinates by a label permutation. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeSourceFaces

open FairDivision.Topology.NerveConnectivity
open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource

set_option linter.deprecated false in
theorem inverse_weight_map {V : Type*} [Fintype V] (e : Equiv.Perm V)
    (F : Finset V) (x y : stdSimplex ℝ V) (weights : y.val ∘ e.toEmbedding = x.val) :
    faceInverseWeight (F.map e.toEmbedding) y = faceInverseWeight F x := by
  classical
  have inside : faceInsideMin (F.map e.toEmbedding) y = faceInsideMin F x := by
    unfold faceInsideMin
    by_cases hF : F.Nonempty
    · have hmap : (F.map e.toEmbedding).Nonempty := Finset.map_nonempty.mpr hF
      simp only [dite_eq_left hF, dite_eq_left hmap, Finset.inf'_map, weights]
    · have hmap : ¬ (F.map e.toEmbedding).Nonempty := fun h => hF (Finset.map_nonempty.mp h)
      simp only [dite_eq_right hF, dite_eq_right hmap]
  let outside := Finset.univ \ F
  have mapOutside : outside.map e.toEmbedding = Finset.univ \ F.map e.toEmbedding := by
    rw [show outside = Finset.univ \ F from rfl, Finset.map_sdiff, Finset.map_univ_equiv]
  have outsideMax : faceOutsideMax (F.map e.toEmbedding) y = faceOutsideMax F x := by
    unfold faceOutsideMax
    dsimp only
    rw [← mapOutside]
    by_cases hF : (Finset.univ \ F).Nonempty
    · have hmap : (outside.map e.toEmbedding).Nonempty := Finset.map_nonempty.mpr hF
      simp only [dite_eq_left hF, dite_eq_left hmap, Finset.sup'_map, weights]
      rfl
    · have hmap : ¬ (outside.map e.toEmbedding).Nonempty := fun h => hF (Finset.map_nonempty.mp h)
      simp only [dite_eq_right hF, dite_eq_right hmap]
  unfold faceInverseWeight
  rw [Finset.card_map, inside, outsideMax]

theorem inverse_weight_relabel {n : ℕ} (perm : Equiv.Perm (Fin n))
    (F : Finset (Vertex n)) (x : Weights n) :
    faceInverseWeight (F.map (vertexPerm perm).toEmbedding) (relabel perm x) =
      faceInverseWeight F x := by
  apply inverse_weight_map (vertexPerm perm) F x (relabel perm x)
  funext g
  change x.val ((vertexPerm perm).symm (vertexPerm perm g)) = x.val g
  rw [Equiv.symm_apply_apply]

end FairDivision.BF.Addendum.ItemsThreeSourceFaces
