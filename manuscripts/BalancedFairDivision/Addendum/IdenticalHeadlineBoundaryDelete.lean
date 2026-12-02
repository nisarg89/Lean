import BalancedFairDivision.Addendum.IdenticalHeadlineBoundaryFace

/-! Step 2 of the boundary lift for the threshold fiber. A basis-polytope point whose
coordinate at one item is fixed to zero lies in the basis polytope of the deletion by
that item, provided the item is coindependent (not a coloop). -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.IdenticalHeadlineBoundaryDelete

open Matroid
open FairDivision.BF.Addendum.IdenticalItemsExistence
open BalancedFairDivision.Addendum.IdenticalItemsSmallRank

/-- Fixing one coordinate to zero: if `{e}` is coindependent and the weight lies in the
basis polytope with coordinate `e` equal to zero, then the weight lies in the basis
polytope of the deletion of `{e}`. -/
theorem basisPolytope_delete_singleton_of_zero
    {Item : Type*} [Fintype Item] {matroid : Matroid Item} {e : Item}
    (coindep : matroid.Coindep {e}) (weight : Item → ℝ)
    (weightInPolytope : weight ∈ basisPolytope matroid) (zeroAtE : weight e = 0) :
    weight ∈ basisPolytope (matroid ＼ {e}) := by
  have hzero : basisIndicator (∅ : Set Item) = 0 := by
    funext item
    simp [basisIndicator]
  have coindepContract : (matroid ／ (∅ : Set Item)).Coindep {e} := by
    rw [contract_empty]
    exact coindep
  have h := basisPolytope_contractDelete_face (core := (∅ : Set Item)) (deleted := {e})
    (Matroid.empty_indep matroid) coindepContract weight weightInPolytope
    (fun item hitem => hitem.elim)
    (fun item hitem => by
      rw [Set.mem_singleton_iff.mp hitem]
      exact zeroAtE)
  simpa [hzero, contract_empty] using h


end FairDivision.BF.Addendum.IdenticalHeadlineBoundaryDelete
