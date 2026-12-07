import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPIndex
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPIndex
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import Mathlib.Tactic

/-!
# Recovery allocation coordinates are the primal payload's literal prefix

Both recovery programs order their allocation variables row-major before
the auxiliary slacks. These equalities specialize the existing physical
index theorems to the prefix consumed by the shared reply reader.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryReplyMatrixLayout

/-- The column LP has one row-major allocation bank followed by `n` slacks. -/
theorem column_prefix_length (n : ℕ) :
    n * n ≤ Fintype.card (SourceColumnLP.Variable n) := by
  simp [SourceColumnLP.Variable]

/-- The correction LP has the allocation bank followed by distance slacks. -/
theorem correction_prefix_length (n : ℕ) :
    n * n ≤ Fintype.card (SupportCorrectionLP.Variable n) := by
  simp [SupportCorrectionLP.Variable]

/-- Read one column-completion allocation coordinate at its physical
prefix address, rather than at a separately supplied lookup address. -/
theorem column_primal_prefix {n : ℕ}
    (x : Fin (Fintype.card (SourceColumnLP.Variable n)) → ℚ)
    (t : Fin (n * n)) :
    x (Fin.castLE (column_prefix_length n) t) =
      SourceColumnLP.completed x
        (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 := by
  let ig := finProdFinEquiv.symm t
  have hAddress : SourceColumnLP.varEquiv n (.inl (ig.1, ig.2)) =
      Fin.castLE (column_prefix_length n) t := by
    apply Fin.ext
    rw [SourceColumnLP.entryVar_index]
    have hForward := congrArg Fin.val (finProdFinEquiv.apply_symm_apply t)
    simpa [ig, finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using hForward
  simp only [SourceColumnLP.completed, ig] at *
  rw [hAddress]

/-- The same prefix-copy program reads the correction LP's matrix bank. -/
theorem correction_primal_prefix {n : ℕ}
    (x : Fin (Fintype.card (SupportCorrectionLP.Variable n)) → ℚ)
    (t : Fin (n * n)) :
    x (Fin.castLE (correction_prefix_length n) t) =
      SupportCorrectionLP.corrected x
        (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 := by
  let ig := finProdFinEquiv.symm t
  have hAddress : SupportCorrectionLP.varEquiv n (.inl (ig.1, ig.2)) =
      Fin.castLE (correction_prefix_length n) t := by
    apply Fin.ext
    rw [SupportCorrectionLP.correctedVar_index]
    have hForward := congrArg Fin.val (finProdFinEquiv.apply_symm_apply t)
    simpa [ig, finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using hForward
  simp only [SupportCorrectionLP.corrected, ig] at *
  rw [hAddress]

end RecoveryReplyMatrixLayout
end FairDivision.FE.Hardness
