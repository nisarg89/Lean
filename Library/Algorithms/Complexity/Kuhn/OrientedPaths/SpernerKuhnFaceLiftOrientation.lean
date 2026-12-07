import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftUnique
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellOrientation

/-!
# Orientation factor of the nested-face Kuhn lift

Prepending the new last simple root changes the root-permutation sign
by the parity of its old final index. This is one algebraic input to
the cross-dimensional directed-door sign rule.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

theorem kuhnFaceLiftCell_sign {d q : ℕ}
    (c : Cell (d + 1) q) :
    kuhnCellSign (kuhnFaceLiftCell c) =
      (-1 : ℤˣ) ^ (d + 1) * kuhnCellSign c := by
  change (kuhnFaceLiftPerm c.perm).sign =
    (-1 : ℤˣ) ^ (d + 1) * c.perm.sign
  simpa [kuhnFaceLiftPerm, Fin.val_last] using
    (Equiv.Perm.sign_decomposeFin'Symm (Fin.last (d + 1)) c.perm)

end FairDivision.FE
