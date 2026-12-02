import BalancedFairDivision.Addendum.CakeQueryLowerRejection

/-!
# Four-row bridge for the rigid forced-cut lemmas

The rigid forced-cut lemmas (`CakeRigidLowerAssembly.forced_cuts_in_H_of_output`
and `forced_cuts_in_B_of_output`) are stated for a `FourPieceOutput` among four
agents. A sixteen-agent division reaches them only through its four rows. The
minimal structural bridge is `FourRowRealization`: four agents of the division
receive, in some order, exactly the four pieces of a `FourPieceOutput`.

This is a `Prop` on the division, not an added hypothesis on the headline. The
identical-profile division `equalBlocks` does not satisfy it: its four row pieces
have total length `4/16`, while the pieces of a `FourPieceOutput` partition
`[0,1]` and have total length `1`.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeQueryLowerFourRow

open MeasureTheory Set CakeQueryModel CakeQueryLowerHeadline
open FairDivision.BF.Addendum.CakeQueryLowerRejection

/-- Four rows of the division realize the four pieces of a connected four-piece
output, each row receiving the piece its assignment names. -/
def FourRowRealization (d : Division 16) : Prop :=
  ∃ (rows : Fin 4 → Fin 16) (output : FourPieceOutput),
    ∀ r : Fin 4, d (rows r) = output.pieceSet (output.assignment r)

/-- The length of each piece of a four-piece output is the difference of its cuts. -/
theorem pieceSet_real (output : FourPieceOutput) (piece : Fin 4) :
    volume.real (output.pieceSet piece) =
      (output.cuts piece.succ : ℝ) - (output.cuts piece.castSucc : ℝ) := by
  unfold FourPieceOutput.pieceSet
  have hle : (output.cuts piece.castSucc : ℝ) ≤ (output.cuts piece.succ : ℝ) :=
    Subtype.coe_le_coe.mpr (output.monotone_cuts (Fin.castSucc_le_succ piece))
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

/-- The four piece lengths of a four-piece output sum to `1`. -/
theorem pieceSet_total (output : FourPieceOutput) :
    ∑ piece : Fin 4, volume.real (output.pieceSet piece) = 1 := by
  simp only [pieceSet_real]
  have h0 : (output.cuts 0 : ℝ) = 0 := output.starts_at_zero
  have h4 : (output.cuts 4 : ℝ) = 1 := output.ends_at_one
  rw [Fin.sum_univ_four]
  have e0 : (0 : Fin 4).castSucc = (0 : Fin 5) := rfl
  have e1 : (1 : Fin 4).castSucc = (1 : Fin 5) := rfl
  have e2 : (2 : Fin 4).castSucc = (2 : Fin 5) := rfl
  have e3 : (3 : Fin 4).castSucc = (3 : Fin 5) := rfl
  have s0 : (0 : Fin 4).succ = (1 : Fin 5) := rfl
  have s1 : (1 : Fin 4).succ = (2 : Fin 5) := rfl
  have s2 : (2 : Fin 4).succ = (3 : Fin 5) := rfl
  have s3 : (3 : Fin 4).succ = (4 : Fin 5) := rfl
  rw [e0, e1, e2, e3, s0, s1, s2, s3]
  linarith

/-- The identical-profile division does not realize four rows. -/
theorem equalBlocks_not_fourRow : ¬ FourRowRealization equalBlocks := by
  rintro ⟨rows, output, hrows⟩
  have hsum : ∑ r : Fin 4, volume.real (equalBlocks (rows r)) = 4 / 16 := by
    simp only [equalBlock_real]
    norm_num
  have hperm : ∑ r : Fin 4, volume.real (equalBlocks (rows r)) =
      ∑ piece : Fin 4, volume.real (output.pieceSet piece) := by
    simp only [hrows]
    exact Equiv.sum_comp output.assignment (fun piece => volume.real (output.pieceSet piece))
  have htotal := pieceSet_total output
  rw [hperm, htotal] at hsum
  norm_num at hsum

end FairDivision.BF.Addendum.CakeQueryLowerFourRow
