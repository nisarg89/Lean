import BalancedFairDivision.Addendum.IdenticalItemsExistence

/-! Step 1 of the boundary lift for the threshold fiber. A basis-polytope point whose
coordinate at one item is fixed to one lies, after removing that item, in the
basis polytope of the contraction. Fixing a coordinate to zero is the deletion case. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.IdenticalHeadlineBoundaryFace

open Matroid
open FairDivision.BF.Addendum.IdenticalItemsExistence
open BalancedFairDivision.Addendum.IdenticalItemsSmallRank

/-- Fixing one coordinate to one: if `{e}` is independent and the weight lies in the
basis polytope with coordinate `e` equal to one, then the weight with `e` removed lies
in the basis polytope of the contraction by `{e}`. -/
theorem basisPolytope_contract_singleton_of_one
    {Item : Type*} [Fintype Item] {matroid : Matroid Item} {e : Item}
    (indep : matroid.Indep {e}) (weight : Item → ℝ)
    (weightInPolytope : weight ∈ basisPolytope matroid) (oneAtE : weight e = 1) :
    (fun item => weight item - basisIndicator {e} item) ∈
      basisPolytope (matroid ／ {e}) := by
  have coindep : (matroid ／ {e}).Coindep (∅ : Set Item) := by
    simp
  simpa using basisPolytope_contractDelete_face indep coindep weight weightInPolytope
    (fun item hitem => by
      rw [Set.mem_singleton_iff.mp hitem]
      exact oneAtE)
    (fun item hitem => hitem.elim)


end FairDivision.BF.Addendum.IdenticalHeadlineBoundaryFace
