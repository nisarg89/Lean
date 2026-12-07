import FairDivision.Definitions
import Mathlib.Data.List.OfFn

/-! Pure owner-row encoding, independent of candidate utility arithmetic. Declarations and proofs are moved unchanged from their original
facades; those facades import this core. -/

set_option autoImplicit false

namespace FairDivision.FE

def rationalParetoOwnerWords {n m : ℕ}
    (A : Allocation n m) : List ℕ :=
  List.ofFn (fun g : Fin m => (A g).val)

theorem rationalParetoOwnerWords_length {n m : ℕ}
    (A : Allocation n m) :
    (rationalParetoOwnerWords A).length = m := by
  simp [rationalParetoOwnerWords]

theorem rationalParetoOwnerWords_get
    {n m : ℕ} (A : Allocation n m) (g : Fin m) :
    (rationalParetoOwnerWords A)[g.val]'
      (by rw [rationalParetoOwnerWords_length]; exact g.isLt) = (A g).val := by
  simp [rationalParetoOwnerWords]

end FairDivision.FE
