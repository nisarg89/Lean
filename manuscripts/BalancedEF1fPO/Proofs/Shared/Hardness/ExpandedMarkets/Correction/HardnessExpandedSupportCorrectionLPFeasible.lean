import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPDecode
import Mathlib.Tactic

/-!
# Pack the rational path correction as an LP feasibility witness

The manuscript's rational row correction supplies a feasible matrix and
a distance bound. Absolute entrywise differences are nonnegative slack
variables. These values satisfy every row of the exact LP used by the
answer decoder.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open Lax109476.LinearProgram
open FairDivision.Finite
open RationalPathMove

/-- Canonical primal-vector packing of a corrected matrix and its
entrywise distance slacks. -/
noncomputable def pack {n : ℕ}
    (Y Z : Fin n → Fin n → ℚ) :
    Fin (Fintype.card (Variable n)) → ℚ := fun j =>
  match (varEquiv n).symm j with
  | .inl (i, g) => Z i g
  | .inr (i, g) => |Z i g - Y i g|

theorem corrected_pack {n : ℕ}
    (Y Z : Fin n → Fin n → ℚ) (i g : Fin n) :
    corrected (pack Y Z) i g = Z i g := by
  simp [corrected, pack]

theorem slack_pack {n : ℕ}
    (Y Z : Fin n → Fin n → ℚ) (i g : Fin n) :
    slack (pack Y Z) i g = |Z i g - Y i g| := by
  simp [slack, pack]

/-- A rational supported correction with bounded L1 distance yields a
feasible primal point of the decoder LP. -/
theorem pack_primalFeasible {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y Z : Fin n → Fin n → ℚ)
    (budget : ℚ)
    (hZ : IsColumnStochasticRat Z)
    (hrow : ∀ i, rowMassRat Z i = 1)
    (hSupport : SupportedOnRat
      (fun i g => allowed i g = true) Z)
    (hbudget :
      (∑ i : Fin n, ∑ g : Fin n,
        |Z i g - Y i g|) ≤ budget) :
    PrimalFeasible (program allowed Y budget)
      (pack Y Z) := by
  classical
  refine ⟨?_, ?_⟩
  · intro j
    cases hvar : (varEquiv n).symm j with
    | inl ig =>
        rcases ig with ⟨i, g⟩
        simpa [pack, hvar] using hZ.1 i g
    | inr ig =>
        rcases ig with ⟨i, g⟩
        simp [pack, hvar]
  · intro r
    obtain ⟨row,rfl⟩ := (rowEquiv n).surjective r
    have hnative :
        rowValue (program allowed Y budget) (pack Y Z)
          ((rowEquiv n) row) =
          nativeRowValue allowed (pack Y Z) row :=
      rowValue_program_eq_native allowed Y budget (pack Y Z) row
    change rowValue (program allowed Y budget) (pack Y Z) ((rowEquiv n) row) ≤
      bound Y budget ((rowEquiv n).symm ((rowEquiv n) row))
    rw [hnative,Equiv.symm_apply_apply]
    cases row with
    | inl kt =>
        rcases kt with ⟨k, t⟩
        fin_cases t
        · simpa [ columnUpperRow, program, bound,
            corrected_pack] using le_of_eq (hZ.2 k)
        · have h := hZ.2 k
          have hl : -(∑ i : Fin n, Z i k) ≤ (-1 : ℚ) := by
            rw [h]
          simpa [ columnLowerRow, program, bound,
            corrected_pack] using hl
        · have h := hrow k
          have hu : (∑ g : Fin n, Z k g) ≤ (1 : ℚ) := by
            simpa [rowMassRat] using le_of_eq h
          simpa [ rowUpperRow, program, bound,
            corrected_pack] using hu
        · have h := hrow k
          have hl : -(∑ g : Fin n, Z k g) ≤ (-1 : ℚ) := by
            rw [show (∑ g : Fin n, Z k g) = 1 by
              simpa [rowMassRat] using h]
          simpa [ rowLowerRow, program, bound,
            corrected_pack] using hl
    | inr rest =>
        cases rest with
        | inl «local» =>
            rcases «local» with ⟨⟨i, g⟩, t⟩
            fin_cases t
            · have hzero : allowed i g = false → Z i g = 0 := by
                intro hfalse
                by_contra hz
                have htrue := hSupport i g hz
                simp [hfalse] at htrue
              by_cases ha : allowed i g = true
              · simp [ supportRow, program, bound,
                  corrected_pack, ha]
              · have hf : allowed i g = false :=
                  Bool.eq_false_iff.mpr ha
                simp [ supportRow, program, bound,
                  corrected_pack, hf, hzero hf]
            · have h : Z i g - |Z i g - Y i g| ≤ Y i g := by
                have habs := le_abs_self (Z i g - Y i g)
                linarith
              simpa [ positiveErrorRow, program, bound,
                corrected_pack, slack_pack] using h
            · have h : -Z i g - |Z i g - Y i g| ≤ -Y i g := by
                have habs := neg_le_abs (Z i g - Y i g)
                linarith
              simpa [ negativeErrorRow, program, bound,
                corrected_pack, slack_pack] using h
        | inr terminal =>
            cases terminal
            simpa [ totalDistanceRow, program, bound,
              slack_pack] using hbudget

end SupportCorrectionLP
end FairDivision.FE.Hardness
