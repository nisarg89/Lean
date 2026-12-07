import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerPointWord
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerGoodCopiesTwoSigns

/-!
# Fixed-size StrongSperner answer relation on Boolean words

The instance carries a promised labeling and its grid dimensions. The
answer word is accepted only when it decodes to exactly `2N` bounded
points and those points satisfy the unit-cluster and sign-coverage
clauses. A later source reduction will encode the labeling circuit and
establish polynomial-time validity checks and answer transformations.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A mathematically valid fixed-size answer is accepted by the word
relation after serialization. -/
theorem StrongSpernerLabel.twoSignAnswerWord_of_solution
    {N M : ℕ} (S : StrongSpernerLabel N M)
    (points : Fin (N + N) → Fin N → Fin M)
    (hpoints : S.IsSolution points) :
    S.IsTwoSignAnswerWord
      (strongSpernerTwoSignAnswerBits points) := by
  exact ⟨points,
    decodeStrongSpernerTwoSignAnswerWord_roundtrip points,
    hpoints⟩

/-- Any finite covering cluster has a canonical fixed-size serialized
answer obtained by the leftmost sign searches. -/
theorem StrongSpernerLabel.twoSignAnswerWord_of_cluster
    {N M K : ℕ} (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (hpoints : S.IsSolution points) :
    S.IsTwoSignAnswerWord
      (strongSpernerTwoSignAnswerBits
        (S.twoSignPoints points hpoints)) := by
  exact S.twoSignAnswerWord_of_solution
    (S.twoSignPoints points hpoints)
    (S.twoSignPoints_solution points hpoints)

/-- The good copies from the Pure-Circuit stage have a fixed-size
accepted Boolean answer word. -/
theorem StrongSpernerLabel.twoSignAnswerWord_of_goodCopies
    {N M K : ℕ} (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (hgood : S.GoodCopiesSolve points good) :
    S.IsTwoSignAnswerWord
      (strongSpernerTwoSignAnswerBits
        (fun j => points
          (S.goodCopyTwoSignIndex points good hgood j))) := by
  exact S.twoSignAnswerWord_of_solution _
    (S.goodCopyTwoSignSolution points good hgood)

end FairDivision.FE.Hardness
