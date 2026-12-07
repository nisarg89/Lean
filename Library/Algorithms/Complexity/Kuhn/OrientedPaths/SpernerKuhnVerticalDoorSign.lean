import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnVerticalSignedSum

/-!
# Vertical sign at a uniquely top-colored lower vertex

Once the top lower color occurs at exactly one vertex, the cofactor sum
collapses to that vertex's low-color door. A rainbow cell has this
uniqueness; deriving it and constructing the directed graph are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A unique top-colored lower vertex makes the upper boundary-door signed
value equal the lower door signed value at that omitted vertex. -/
theorem kuhnSignedFacet_lift_zero_eq_lower {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q) (m : Fin (d + 2))
    (hm : (kuhnFaceColor C).color (c.vertex m) = Fin.last (d + 1))
    (hunique : ∀ k : Fin (d + 2),
      (kuhnFaceColor C).color (c.vertex k) = Fin.last (d + 1) → k = m) :
    kuhnSignedFacet C.color (kuhnFaceLiftCell c) 0 =
      kuhnSignedFacet (kuhnFaceColor C).color c m := by
  rw [kuhnSignedFacet_lift_zero_sum]
  calc
    (∑ k : Fin (d + 2),
      (if (kuhnFaceColor C).color (c.vertex k) = Fin.last (d + 1)
       then (1 : ℤ) else 0) *
        kuhnSignedFacet (kuhnFaceColor C).color c k) =
      (if (kuhnFaceColor C).color (c.vertex m) = Fin.last (d + 1)
       then (1 : ℤ) else 0) *
        kuhnSignedFacet (kuhnFaceColor C).color c m := by
          apply Finset.sum_eq_single m
          · intro k _ hkm
            have hnot : (kuhnFaceColor C).color (c.vertex k) ≠
                Fin.last (d + 1) := by
              intro hk
              exact hkm (hunique k hk)
            simp [hnot]
          · simp
    _ = _ := by simp [hm]

end FairDivision.FE
