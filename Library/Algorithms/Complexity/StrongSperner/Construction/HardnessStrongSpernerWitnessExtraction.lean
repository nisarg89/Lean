import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerSolution
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Vector.Mem

/-!
# Extracting the good-copy StrongSperner witness

The paper extracts precisely the good copies of a Pure-Circuit solution.
Sorting their finite index set gives an executable, fixed-size vector.
Mathlib supplies the sorted-finset length and vector-membership bridges.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Good copy indices in deterministic increasing order. -/
def goodCopyVector {K : ℕ} (good : Finset (Fin K)) :
    List.Vector (Fin K) good.card :=
  ⟨good.sort (· ≤ ·), good.length_sort (· ≤ ·)⟩

/-- The fixed-size list of points extracted from all good copies. -/
def enumeratedGoodPoints {N M K : ℕ}
    (points : Fin K → Fin N → Fin M) (good : Finset (Fin K)) :
    Fin good.card → Fin N → Fin M :=
  fun j => points ((goodCopyVector good).get j)

/-- Every entry in the extracted vector is a good copy. -/
theorem goodCopyVector_get_mem {K : ℕ}
    (good : Finset (Fin K)) (j : Fin good.card) :
    (goodCopyVector good).get j ∈ good := by
  apply (good.mem_sort (· ≤ ·)).mp
  simpa [goodCopyVector] using
    (List.Vector.get_mem j (goodCopyVector good))

/-- Every good copy occurs in the extracted vector. -/
theorem goodCopyVector_exists_get {K : ℕ}
    (good : Finset (Fin K)) (k : Fin K) (hk : k ∈ good) :
    ∃ j : Fin good.card, (goodCopyVector good).get j = k := by
  apply (List.Vector.mem_iff_get k (goodCopyVector good)).mp
  simpa [goodCopyVector] using
    (good.mem_sort (· ≤ ·)).mpr hk

/-- The paper's good-copy collection becomes the finite StrongSperner
answer relation, without inserting arbitrary extra points. -/
theorem StrongSpernerLabel.solution_of_goodCopiesSolve
    {N M K : ℕ} (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M) (good : Finset (Fin K))
    (hgood : S.GoodCopiesSolve points good) :
    S.IsSolution (enumeratedGoodPoints points good) := by
  rcases hgood with ⟨hcluster, hcover⟩
  constructor
  · intro a b i
    exact hcluster ((goodCopyVector good).get a)
      (goodCopyVector_get_mem good a)
      ((goodCopyVector good).get b)
      (goodCopyVector_get_mem good b) i
  · intro i sign
    obtain ⟨k, hk, hlabel⟩ := hcover i sign
    obtain ⟨j, hj⟩ := goodCopyVector_exists_get good k hk
    refine ⟨j, ?_⟩
    simpa [enumeratedGoodPoints, hj] using hlabel

end FairDivision.FE.Hardness
