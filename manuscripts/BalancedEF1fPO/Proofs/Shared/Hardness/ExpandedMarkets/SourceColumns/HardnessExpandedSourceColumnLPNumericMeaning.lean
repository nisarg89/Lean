import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPClassifierRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPInverseIndex
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPNumericMeaning
import Mathlib.Tactic

/-!
# Numeric meaning of the fixed source-column LP classifier

The arithmetic row/column ranges of the physical command agree with
the typed finite sums and pairs of the exact LP.  The single support
bit read uses the shared row-major allowed-edge table.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open FairDivision.FE

/-- The physical support bit at a row-major entry. -/
def allowedNumeric {n : ℕ}
    (allowed : Fin n → Fin n → Bool) (t : ℕ) : Bool :=
  SupportCorrectionLP.allowedNumeric allowed t

theorem allowedNumeric_entry {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (i g : Fin n) :
    allowedNumeric allowed (i.val * n + g.val) =
      allowed i g := by
  exact SupportCorrectionLP.allowedNumeric_entry allowed i g

/-- The first numeric row bank is the column quota bank. -/
theorem matrixNumericCode_column {n : ℕ}
    (hn : 0 < n)
    (allowed : Fin n → Fin n → Bool)
    (r : Fin (Fintype.card (Constraint n)))
    (v : Fin (Fintype.card (Variable n)))
    (hr : r.val < n * 2) :
    matrixNumericCode n r.val v.val
      (allowedNumeric allowed) =
    matrixCode allowed
      ((rowEquiv n).symm r)
      ((varEquiv n).symm v) := by
  rw [rowEquiv_symm_column r hr]
  by_cases hv : v.val < n * n
  · rw [varEquiv_symm_entry hn v hv]
    simp [matrixNumericCode, matrixCode, hr, Nat.not_le_of_gt hv, Fin.ext_iff]
  · have hslack := Nat.le_of_not_gt hv
    rw [varEquiv_symm_surplus v hslack]
    simp [matrixNumericCode, matrixCode, hr, hslack]

/-- The second row bank compares the current variable entry with the
entry named by the restriction row. -/
theorem matrixNumericCode_entry {n : ℕ}
    (hn : 0 < n)
    (allowed : Fin n → Fin n → Bool)
    (r : Fin (Fintype.card (Constraint n)))
    (v : Fin (Fintype.card (Variable n)))
    (hlo : n * 2 ≤ r.val)
    (hhi : r.val < n * 2 + (n * n) * 2) :
    matrixNumericCode n r.val v.val
      (allowedNumeric allowed) =
    matrixCode allowed
      ((rowEquiv n).symm r)
      ((varEquiv n).symm v) := by
  rw [rowEquiv_symm_entry hn r hlo hhi]
  have hcolumn := Nat.not_lt_of_ge hlo
  by_cases hv : v.val < n * n
  · rw [varEquiv_symm_entry hn v hv]
    let entry := (r.val - n * 2) / 2
    have hentry : entry < n * n := by dsimp [entry]; omega
    let i : Fin n := ⟨entry / n, (Nat.div_lt_iff_lt_mul hn).2 hentry⟩
    let g : Fin n := ⟨entry % n, Nat.mod_lt _ hn⟩
    have hindex : i.val * n + g.val = entry := by
      simpa [i, g, Nat.mul_comm] using Nat.div_add_mod entry n
    have hallow : allowedNumeric allowed entry = allowed i g := by
      rw [← hindex, allowedNumeric_entry]
    simp [matrixNumericCode, matrixCode, hcolumn, hhi, Nat.not_le_of_gt hv,
      Fin.ext_iff, ← Nat.ext_div_mod_iff, entry, i, g] at hallow ⊢
    rw [hallow]
  · have hslack := Nat.le_of_not_gt hv
    rw [varEquiv_symm_surplus v hslack]
    simp [matrixNumericCode, matrixCode, hcolumn, hhi, hslack]

/-- The third row bank contains row-surplus and row-price caps. -/
theorem matrixNumericCode_buyer {n : ℕ}
    (hn : 0 < n)
    (allowed : Fin n → Fin n → Bool)
    (r : Fin (Fintype.card (Constraint n)))
    (v : Fin (Fintype.card (Variable n)))
    (hlo : n * 2 + (n * n) * 2 ≤ r.val)
    (hhi : r.val <
      n * 2 + (n * n) * 2 + n * 2) :
    matrixNumericCode n r.val v.val
      (allowedNumeric allowed) =
    matrixCode allowed
      ((rowEquiv n).symm r)
      ((varEquiv n).symm v) := by
  rw [rowEquiv_symm_buyer r hlo hhi]
  have hcolumn : ¬ r.val < n * 2 := by omega
  have hentry := Nat.not_lt_of_ge hlo
  by_cases hv : v.val < n * n
  · rw [varEquiv_symm_entry hn v hv]
    simp [matrixNumericCode, matrixCode, hcolumn, hentry, hhi, Nat.not_le_of_gt hv, Fin.ext_iff]
  · have hslack := Nat.le_of_not_gt hv
    rw [varEquiv_symm_surplus v hslack]
    simp [matrixNumericCode, matrixCode, hcolumn, hentry, hhi, hslack, Fin.ext_iff, eq_comm]

/-- The final numeric row charges only surplus variables. -/
theorem matrixNumericCode_budget {n : ℕ}
    (hn : 0 < n)
    (allowed : Fin n → Fin n → Bool)
    (r : Fin (Fintype.card (Constraint n)))
    (v : Fin (Fintype.card (Variable n)))
    (hlo : n * 2 + (n * n) * 2 + n * 2 ≤
      r.val) :
    matrixNumericCode n r.val v.val
      (allowedNumeric allowed) =
    matrixCode allowed
      ((rowEquiv n).symm r)
      ((varEquiv n).symm v) := by
  rw [rowEquiv_symm_budget r hlo]
  have hcolumn : ¬ r.val < n * 2 := by omega
  have hentry : ¬ r.val < n * 2 + n * n * 2 := by omega
  have hbuyer := Nat.not_lt_of_ge hlo
  by_cases hv : v.val < n * n
  · rw [varEquiv_symm_entry hn v hv]
    simp [matrixNumericCode, matrixCode, hcolumn, hentry, hbuyer, Nat.not_le_of_gt hv]
  · have hslack := Nat.le_of_not_gt hv
    rw [varEquiv_symm_surplus v hslack]
    simp [matrixNumericCode, matrixCode, hcolumn, hentry, hbuyer, hslack]

/-- Every numeric matrix entry denotes the typed LP coefficient. -/
theorem matrixNumericCode_value {n : ℕ}
    (hn : 0 < n)
    (allowed : Fin n → Fin n → Bool)
    (r : Fin (Fintype.card (Constraint n)))
    (v : Fin (Fintype.card (Variable n))) :
    matrixNumericCode n r.val v.val
      (allowedNumeric allowed) =
    matrixCode allowed
      ((rowEquiv n).symm r)
      ((varEquiv n).symm v) := by
  by_cases hcol : r.val < n * 2
  · exact matrixNumericCode_column hn allowed r v hcol
  · by_cases hentry :
        r.val < n * 2 + (n * n) * 2
    · exact matrixNumericCode_entry hn allowed r v
        (by omega) hentry
    · by_cases hbuyer :
          r.val < n * 2 + (n * n) * 2 + n * 2
      · exact matrixNumericCode_buyer hn allowed r v
          (by omega) hbuyer
      · exact matrixNumericCode_budget hn allowed r v
          (by omega)

/-- The numeric right-side branch has the typed LP descriptor. -/
theorem boundNumericCode_value {n : ℕ}
    (hn : 0 < n)
    (r : Fin (Fintype.card (Constraint n))) :
    (let n2 := n * n
     if r.val < n * 2 then
       if r.val % 2 = 0 then
         (⟨1, 0, 0⟩ : ComparisonLaxNumericCode)
       else ⟨2, 0, 0⟩
     else if r.val < n * 2 + n2 * 2 then
       let off := r.val - n * 2
       if off % 2 = 0 then ⟨3, off / 2, 1⟩
       else ⟨0, 0, 0⟩
     else if r.val < n * 2 + n2 * 2 + n * 2 then
       let off := r.val - (n * 2 + n2 * 2)
       if off % 2 = 0 then ⟨1, 0, 0⟩
       else ⟨3, n2 + n + off / 2, 0⟩
     else ⟨3, n2 + n + n, 0⟩) =
      boundCode ((rowEquiv n).symm r) := by
  by_cases hcol : r.val < n * 2
  · rw [rowEquiv_symm_column r hcol]
    simp [boundCode, hcol]
  · by_cases hentry :
        r.val < n * 2 + (n * n) * 2
    · rw [rowEquiv_symm_entry hn r
        (by omega) hentry]
      simp [boundCode, hcol, hentry,
        Nat.div_add_mod, Nat.mul_comm]
    · by_cases hbuyer :
          r.val < n * 2 + (n * n) * 2 + n * 2
      · rw [rowEquiv_symm_buyer r
          (by omega) hbuyer]
        simp [boundCode, hcol, hentry, hbuyer]
      · rw [rowEquiv_symm_budget r (by omega)]
        simp [boundCode, hcol, hentry, hbuyer]

/-- The flat physical numeric code equals the typed four-way code. -/
theorem flatNumericCode_value {n : ℕ}
    (hn : 0 < n)
    (allowed : Fin n → Fin n → Bool)
    (t : Fin (entryCount n)) :
    flatNumericCode n t.val
      (allowedNumeric allowed) =
    flatCode allowed t := by
  have hrows : n * 2 + n * n * 2 + n * 2 + 1 = Fintype.card (Constraint n) := by
    rw [row_card]
    omega
  have hcols : n * n + n = Fintype.card (Variable n) := (var_card n).symm
  unfold flatNumericCode flatCode
  dsimp only
  rw [hrows, hcols]
  by_cases hmat : t.val < Fintype.card (Constraint n) * Fintype.card (Variable n)
  · simp only [ite_eq_left hmat, dite_eq_left hmat]
    let k : Fin (Fintype.card (Constraint n) * Fintype.card (Variable n)) := ⟨t.val, hmat⟩
    exact matrixNumericCode_value hn allowed k.divNat k.modNat
  · by_cases hb : t.val < Fintype.card (Constraint n) * Fintype.card (Variable n) +
        Fintype.card (Constraint n)
    · simp only [ite_eq_right hmat, dite_eq_right hmat, ite_eq_left hb, dite_eq_left hb]
      let r : Fin (Fintype.card (Constraint n)) :=
        ⟨t.val - Fintype.card (Constraint n) * Fintype.card (Variable n), by omega⟩
      simpa only [r, hcols] using boundNumericCode_value hn r
    · simp only [ite_eq_right hmat, dite_eq_right hmat, ite_eq_right hb, dite_eq_right hb, objectiveCode]

end SourceColumnLP
end FairDivision.FE.Hardness
