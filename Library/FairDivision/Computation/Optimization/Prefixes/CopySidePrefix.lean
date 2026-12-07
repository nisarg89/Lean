import FairDivision.Computation.Optimization.Prefixes.PrefixPositive
import FairDivision.Finite.ExactFairness.CopySignSides

/-!
# Original price prefixes represented by item copies

A fixed-tag copy of an item is an injective relabeling. Since a prefix
maximum ignores nonpositive entries, it can be computed on the positive
owner copies of either allocation.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A positive sign-side copy list has exactly the same prefix maximum
as the corresponding original item bundle. -/
theorem prefixBest_eq_positiveSideCopies {n m : ℕ}
    (A : Allocation n m) (p : Fin m → ℝ)
    (i : Fin n) (b : Bool) (k : ℕ) :
    prefixBest p (bundle A i) k =
      finitePrefixBest (itemCopyPrice p) (positiveSideCopies A p i b) k := by
  classical
  have hinj : Set.InjOn (fun g : Fin m => (g,b))
      ((bundle A i).filter (fun g => 0 < p g)) := by
    intro g _ h _ heq
    exact congrArg Prod.fst heq
  have h := finitePrefixBest_image_of_injOn
    (fun g : Fin m => (g,b)) (itemCopyPrice p)
    ((bundle A i).filter (fun g => 0 < p g)) hinj k
  change finitePrefixBest p ((bundle A i).filter (fun g => 0 < p g)) k =
    finitePrefixBest (itemCopyPrice p) (positiveSideCopies A p i b) k at h
  calc
    prefixBest p (bundle A i) k =
        finitePrefixBest p (bundle A i) k :=
      (finitePrefixBest_fin p (bundle A i) k).symm
    _ = finitePrefixBest p ((bundle A i).filter (fun g => 0 < p g)) k :=
      finitePrefixBest_eq_filter_pos p (bundle A i) k
    _ = _ := h

end FairDivision.Optimization
