import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellWordDecode
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Card

/-!
# Computable finite permutation from decoded Kuhn-cell fields

A malformed binary field is mapped to its own index by the total candidate
function. Validity checking will require that every field is in range and
that this function is injective. The inverse uses the finite search in
`Fintype.bijInv`, rather than the noncomputable inverse in
`Equiv.ofBijective`.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Total candidate permutation map parsed from fixed-width binary fields. -/
def kuhnFieldPermFun {d q : ℕ} (f : KuhnCellFields d q) : Fin d → Fin d :=
  fun i => if h : (f.perm i).toNat < d then ⟨(f.perm i).toNat, h⟩ else i

/-- A finite injective candidate has a computable inverse. -/
def finPermOfInjective {d : ℕ} (p : Fin d → Fin d)
    (hp : Function.Injective p) : Equiv.Perm (Fin d) :=
  let hbij : Function.Bijective p :=
    ⟨hp, Finite.surjective_of_injective hp⟩
  { toFun := p
    invFun := Fintype.bijInv hbij
    left_inv := Fintype.leftInverse_bijInv hbij
    right_inv := Fintype.rightInverse_bijInv hbij }

/-- The decoded permutation is executable after its finite injectivity test. -/
def kuhnFieldPerm {d q : ℕ} (f : KuhnCellFields d q)
    (hf : Function.Injective (kuhnFieldPermFun f)) : Equiv.Perm (Fin d) :=
  finPermOfInjective (kuhnFieldPermFun f) hf

/-- The candidate map recovers the permutation of every valid cell. -/
theorem kuhnFieldPermFun_fields {d q : ℕ} (c : Cell d q) :
    kuhnFieldPermFun (kuhnCellFields c) = c.perm := by
  funext i
  apply Fin.ext
  simp [kuhnFieldPermFun, kuhnCellFields, (c.perm i).isLt]

/-- The finite-search inverse yields exactly the source cell permutation. -/
theorem kuhnFieldPerm_fields {d q : ℕ} (c : Cell d q)
    (hf : Function.Injective (kuhnFieldPermFun (kuhnCellFields c))) :
    kuhnFieldPerm (kuhnCellFields c) hf = c.perm := by
  apply Equiv.ext
  intro i
  exact congrFun (kuhnFieldPermFun_fields c) i

end FairDivision.FE
