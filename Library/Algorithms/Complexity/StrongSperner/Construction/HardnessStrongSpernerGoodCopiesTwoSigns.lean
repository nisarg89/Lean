import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerTwoSignWitness
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerWitnessExtraction

/-!
# Two-sign answer extracted from the good circuit copies

The Pure-Circuit selection argument produces a finite set of good copies.
The previous extraction enumerates exactly that set. This module then
selects only two witnesses per StrongSperner coordinate and maps their
indices back to original circuit copies. It supplies the precise
mathematical answer that the source word-level decoder must serialize.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {N M K : ℕ}

/-- The fixed-size selected answer refers to actual original copy indices.
The `Fin good.card` index from `twoSignIndices` is mapped through the
sorted good-copy vector. -/
def StrongSpernerLabel.goodCopyTwoSignIndex
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (hgood : S.GoodCopiesSolve points good) :
    Fin (N + N) → Fin K :=
  fun j => (goodCopyVector good).get
    (S.twoSignIndices
      (enumeratedGoodPoints points good)
      (S.solution_of_goodCopiesSolve points good hgood) j)

/-- Every selected output refers to a good copy, so none is introduced
by padding or by an arbitrary default. -/
theorem StrongSpernerLabel.goodCopyTwoSignIndex_mem
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (hgood : S.GoodCopiesSolve points good)
    (j : Fin (N + N)) :
    S.goodCopyTwoSignIndex points good hgood j ∈ good := by
  exact goodCopyVector_get_mem good _

/-- The indexed original points are definitionally the two-sign
subselection of the enumerated good-copy points. -/
theorem StrongSpernerLabel.goodCopyTwoSignPoint_eq
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (hgood : S.GoodCopiesSolve points good)
    (j : Fin (N + N)) :
    points (S.goodCopyTwoSignIndex points good hgood j) =
      S.twoSignPoints
        (enumeratedGoodPoints points good)
        (S.solution_of_goodCopiesSolve points good hgood) j := by
  rfl

/-- The final selected points satisfy both the unit-cluster and
sign-coverage clauses of StrongSperner. -/
theorem StrongSpernerLabel.goodCopyTwoSignSolution
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (hgood : S.GoodCopiesSolve points good) :
    S.IsSolution
      (fun j => points (S.goodCopyTwoSignIndex points good hgood j)) := by
  simpa only [S.goodCopyTwoSignPoint_eq points good hgood] using
    S.twoSignPoints_solution
      (enumeratedGoodPoints points good)
      (S.solution_of_goodCopiesSolve points good hgood)

end FairDivision.FE.Hardness
