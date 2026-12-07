import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPClassifierRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPInverseIndex
import Mathlib.Tactic

/-!
# Numeric meaning of the common-gain LP physical classifier

The fixed classifier uses the numeric row-major layout of buyers,
goods, gain rows, allocation columns, and the two split gain columns.
These arithmetic ranges agree exactly with the typed common LP
coefficient, bound, and objective descriptors.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open FairDivision.FE

/-- Matrix code in one buyer-quota row. -/
theorem matrixNumericCode_agent {A : ℕ}
    (hA : 0 < A)
    (r : Fin (Fintype.card (CommonLPRow A)))
    (v : Fin (Fintype.card (CommonLPVar A)))
    (hr : r.val < A) :
    matrixNumericCode A r.val v.val =
      matrixCode
        ((rowEquiv A).symm r)
        ((varEquiv A).symm v) := by
  have htwo : r.val < 2 * A := by omega
  rw [rowEquiv_symm_agent r hr]
  by_cases hv : v.val < A * A
  · rw [varEquiv_symm_allocation hA v hv]
    simp [matrixNumericCode, matrixCode, hr, hv]
  · have htop : v.val = A * A ∨
        v.val = A * A + 1 := by
      have ht : v.val < A * A + 2 := by
        simpa only [var_card] using v.isLt
      omega
    rcases htop with hneg | hpos
    · rw [varEquiv_symm_negativeGain v hneg]
      simp [matrixNumericCode, matrixCode,
        htwo, hv, hneg]
    · rw [varEquiv_symm_positiveGain v hpos]
      simp [matrixNumericCode, matrixCode,
        htwo, hv, hpos]

/-- Matrix code in one good-quota row. -/
theorem matrixNumericCode_good {A : ℕ}
    (hA : 0 < A)
    (r : Fin (Fintype.card (CommonLPRow A)))
    (v : Fin (Fintype.card (CommonLPVar A)))
    (hlo : A ≤ r.val) (hhi : r.val < 2 * A) :
    matrixNumericCode A r.val v.val =
      matrixCode
        ((rowEquiv A).symm r)
        ((varEquiv A).symm v) := by
  have hnotagent : ¬r.val < A := by omega
  rw [rowEquiv_symm_good r hlo hhi]
  by_cases hv : v.val < A * A
  · rw [varEquiv_symm_allocation hA v hv]
    simp [matrixNumericCode, matrixCode,
      hnotagent, hhi, hv]
  · have htop : v.val = A * A ∨
        v.val = A * A + 1 := by
      have ht : v.val < A * A + 2 := by
        simpa only [var_card] using v.isLt
      omega
    rcases htop with hneg | hpos
    · rw [varEquiv_symm_negativeGain v hneg]
      simp [matrixNumericCode, matrixCode,
        hlo, hhi, hv, hneg]
    · rw [varEquiv_symm_positiveGain v hpos]
      simp [matrixNumericCode, matrixCode,
        hlo, hhi, hv, hpos]

/-- Matrix code in one common-gain row. -/
theorem matrixNumericCode_gain {A : ℕ}
    (hA : 0 < A)
    (r : Fin (Fintype.card (CommonLPRow A)))
    (v : Fin (Fintype.card (CommonLPVar A)))
    (hlo : 2 * A ≤ r.val) :
    matrixNumericCode A r.val v.val =
      matrixCode
        ((rowEquiv A).symm r)
        ((varEquiv A).symm v) := by
  have hnotagent : ¬r.val < A := by omega
  have hnotgood : ¬r.val < 2 * A := by omega
  rw [rowEquiv_symm_gain r hlo]
  by_cases hv : v.val < A * A
  · rw [varEquiv_symm_allocation hA v hv]
    by_cases hindex : r.val - 2 * A = v.val / A <;>
      simp [matrixNumericCode, matrixCode,
        hnotagent, hnotgood, hv, hindex]
  · have htop : v.val = A * A ∨
        v.val = A * A + 1 := by
      have ht : v.val < A * A + 2 := by
        simpa only [var_card] using v.isLt
      omega
    rcases htop with hneg | hpos
    · rw [varEquiv_symm_negativeGain v hneg]
      simp [matrixNumericCode, matrixCode,
        hnotgood, hv, hneg]
    · rw [varEquiv_symm_positiveGain v hpos]
      simp [matrixNumericCode, matrixCode,
        hnotgood, hv, hpos]

/-- Every numeric matrix coordinate has its typed descriptor. -/
theorem matrixNumericCode_value {A : ℕ}
    (hA : 0 < A)
    (r : Fin (Fintype.card (CommonLPRow A)))
    (v : Fin (Fintype.card (CommonLPVar A))) :
    matrixNumericCode A r.val v.val =
      matrixCode
        ((rowEquiv A).symm r)
        ((varEquiv A).symm v) := by
  by_cases hbuyer : r.val < A
  · exact matrixNumericCode_agent hA r v hbuyer
  · by_cases hgood : r.val < 2 * A
    · exact matrixNumericCode_good hA r v
        (by omega) hgood
    · exact matrixNumericCode_gain hA r v
        (by omega)

/-- The numeric right-side branch agrees with the typed bound. -/
theorem boundNumericCode_value {A : ℕ}
    (r : Fin (Fintype.card (CommonLPRow A))) :
    (if r.val < 2 * A then
       (⟨1, 0, 0⟩ : ComparisonLaxNumericCode)
     else ⟨3, A * A + (r.val - 2 * A), 1⟩) =
      boundCode ((rowEquiv A).symm r) := by
  by_cases hbuyer : r.val < A
  · have htwo : r.val < 2 * A := by omega
    rw [rowEquiv_symm_agent r hbuyer]
    simp [boundCode, htwo]
  · by_cases hgood : r.val < 2 * A
    · rw [rowEquiv_symm_good r
        (by omega) hgood]
      simp [boundCode, hgood]
    · rw [rowEquiv_symm_gain r (by omega)]
      simp [boundCode, hgood]

/-- The numeric objective branch agrees with the typed objective. -/
theorem objectiveNumericCode_value {A : ℕ}
    (v : Fin (Fintype.card (CommonLPVar A))) :
    (if v.val < A * A then
       (⟨0, 0, 0⟩ : ComparisonLaxNumericCode)
     else if v.val = A * A + 1 then
       ⟨1, 0, 0⟩
     else ⟨2, 0, 0⟩) =
      objectiveCode ((varEquiv A).symm v) := by
  by_cases hv : v.val < A * A
  · have hA : 0 < A := by
      by_contra hz
      have : A = 0 := by omega
      subst A
      omega
    rw [varEquiv_symm_allocation hA v hv]
    simp [objectiveCode, hv]
  · have htop : v.val = A * A ∨
        v.val = A * A + 1 := by
      have ht : v.val < A * A + 2 := by
        simpa only [var_card] using v.isLt
      omega
    rcases htop with hneg | hpos
    · rw [varEquiv_symm_negativeGain v hneg]
      simp [objectiveCode, hv, hneg]
    · rw [varEquiv_symm_positiveGain v hpos]
      simp [objectiveCode, hv, hpos]

/-- The full flat numeric code matches the typed common LP code. -/
theorem flatNumericCode_value {A : ℕ}
    (hA : 0 < A)
    (t : Fin (entryCount A)) :
    flatNumericCode A t.val = flatCode A t := by
  have hflat : flatNumericCode A t.val =
      (if t.val <
          Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A) then
        matrixNumericCode A
          (t.val / Fintype.card (CommonLPVar A))
          (t.val % Fintype.card (CommonLPVar A))
      else if t.val <
          Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A) +
            Fintype.card (CommonLPRow A) then
        if t.val -
            Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A) < 2 * A then
          (⟨1, 0, 0⟩ : ComparisonLaxNumericCode)
        else ⟨3, A * A +
          (t.val - Fintype.card (CommonLPRow A) *
            Fintype.card (CommonLPVar A) - 2 * A), 1⟩
      else if t.val -
          (Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A) +
            Fintype.card (CommonLPRow A)) < A * A then
        ⟨0, 0, 0⟩
      else if t.val -
          (Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A) +
            Fintype.card (CommonLPRow A)) = A * A + 1 then
        ⟨1, 0, 0⟩
      else ⟨2, 0, 0⟩) := by
    simp only [flatNumericCode, row_card, var_card]
  rw [hflat]
  by_cases hmat : t.val <
      Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A)
  · let k : Fin
        (Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A)) :=
      ⟨t.val, hmat⟩
    simpa only [flatCode, dif_pos hmat, if_pos hmat,
      k, Fin.divNat, Fin.modNat] using
      (matrixNumericCode_value hA k.divNat k.modNat)
  · by_cases hb : t.val <
        Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A) +
          Fintype.card (CommonLPRow A)
    · let r : Fin (Fintype.card (CommonLPRow A)) :=
        ⟨t.val - Fintype.card (CommonLPRow A) *
          Fintype.card (CommonLPVar A), by omega⟩
      simpa only [flatCode, dif_neg hmat, if_neg hmat,
        dif_pos hb, if_pos hb, r] using
        (boundNumericCode_value r)
    · let v : Fin (Fintype.card (CommonLPVar A)) :=
        ⟨t.val -
          (Fintype.card (CommonLPRow A) * Fintype.card (CommonLPVar A) +
            Fintype.card (CommonLPRow A)), by
              have ht := t.isLt
              dsimp [entryCount] at ht
              omega⟩
      simpa only [flatCode, dif_neg hmat, if_neg hmat,
        dif_neg hb, if_neg hb, v] using
        (objectiveNumericCode_value v)

end RationalCommonLP
end FairDivision.FE.Hardness
