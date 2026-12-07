import FairDivision.LinearAlgebra.RankMinorConverse

/-! Compatibility names for the unchanged shared matrix-minor proofs. -/

namespace FairDivision.FE

export FairDivision.LinearAlgebra
  (exists_nonzero_minor_at_rank
   rank_eq_of_all_minors_nonzero_iff
   rank_eq_of_all_minors_nonzero_iff_cross_field
   rank_submatrix_eq_of_all_minors_nonzero_iff_cross_field
   rank_submatrix_eq_of_all_minors_nonzero_iff)

end FairDivision.FE
