import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.RankMinorConverse

/-!
# Matrix rank under field embeddings

This carries a rank condition proved over rational data to the real linear
system used by arbitrary supporting welfare weights and row potentials.
It is a direct consequence of the cross-field rank-by-minors criterion.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Mapping matrix entries through an injective field homomorphism leaves
all selected row/column ranks unchanged. -/
theorem rank_submatrix_map_eq_of_injective_field_hom
    {K L : Type*} [Field K] [Field L]
    {R C A B : Type*}
    [Fintype R] [Fintype C] [Fintype A] [Fintype B]
    (f : K →+* L) (hf : Function.Injective f)
    (M : Matrix R C K) (rows : A → R) (cols : B → C) :
    ((M.map f).submatrix rows cols).rank =
      (M.submatrix rows cols).rank := by
  classical
  apply rank_submatrix_eq_of_all_minors_nonzero_iff_cross_field
  intro k r c
  have hdet : (((M.map f).submatrix r c).det) =
      f ((M.submatrix r c).det) := by
    rw [Matrix.submatrix_map, RingHom.map_det]
    rfl
  rw [hdet]
  constructor
  · intro h hzero
    exact h (by rw [hzero]; simp)
  · intro h hzero
    exact h (hf (by simpa using hzero))

end FairDivision.FE
