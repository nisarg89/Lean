import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPClassifierRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPInverseIndex
import Mathlib.Tactic

/-!
# Numeric meaning of the correction-LP physical classifier

The fixed machine sees natural row and column addresses.  The typed LP
uses finite sums and pairs.  These lemmas identify each arithmetic bank
with the exact typed descriptor, including the allowed-edge bit read.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open FairDivision.FE

/-- Row-major Boolean support table used by the physical classifier. -/
def allowedNumeric {n : ℕ}
    (allowed : Fin n → Fin n → Bool) (t : ℕ) : Bool :=
  if h : t < n * n then
    let k : Fin (n * n) := ⟨t, h⟩
    let ig := finProdFinEquiv.symm k
    allowed ig.1 ig.2
  else false

/-- The numeric support table reads the intended source pair. -/
theorem allowedNumeric_entry {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (i g : Fin n) :
    allowedNumeric allowed (i.val * n + g.val) =
      allowed i g := by
  have hindex : (finProdFinEquiv (i, g)).val = i.val * n + g.val := by
    simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [← hindex, allowedNumeric, dif_pos (finProdFinEquiv (i, g)).isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply]

private theorem divAndMod_eq_iff {n a b : ℕ} :
    (a / n = b / n ∧ a % n = b % n) ↔ a = b := by
  constructor
  · rintro ⟨hdiv, hmod⟩
    calc
      a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
      _ = n * (b / n) + b % n := by rw [hdiv, hmod]
      _ = b := Nat.div_add_mod b n
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- A quota-row numeric coefficient is the typed quota coefficient. -/
theorem matrixNumericCode_quota {n : ℕ}
    (hn : 0 < n)
    (allowed : Fin n → Fin n → Bool)
    (r : Fin (Fintype.card (Constraint n)))
    (v : Fin (Fintype.card (Variable n)))
    (hr : r.val < n * 4) :
    matrixNumericCode n r.val v.val
      (allowedNumeric allowed) =
    matrixCode allowed
      ((rowEquiv n).symm r)
      ((varEquiv n).symm v) := by
  rw [rowEquiv_symm_quota r hr]
  by_cases hv : v.val < n * n
  · rw [varEquiv_symm_corrected hn v hv]
    have hlt : r.val % 4 < 4 := Nat.mod_lt _ (by decide)
    have hk : r.val % 4 = 0 ∨ r.val % 4 = 1 ∨ r.val % 4 = 2 ∨ r.val % 4 = 3 := by omega
    rcases hk with hk | hk | hk | hk <;>
      simp [matrixNumericCode, matrixCode, hr, Nat.not_le_of_gt hv, Fin.ext_iff, hk]
  · have hslack := Nat.le_of_not_gt hv
    rw [varEquiv_symm_slack hn v hslack]
    simp [matrixNumericCode, matrixCode, hr, hslack]

/-- A local support/distance row has exactly the intended pair,
kind, and source support bit. -/
theorem matrixNumericCode_local {n : ℕ}
    (hn : 0 < n)
    (allowed : Fin n → Fin n → Bool)
    (r : Fin (Fintype.card (Constraint n)))
    (v : Fin (Fintype.card (Variable n)))
    (hlo : n * 4 ≤ r.val)
    (hhi : r.val < n * 4 + (n * n) * 3) :
    matrixNumericCode n r.val v.val
      (allowedNumeric allowed) =
    matrixCode allowed
      ((rowEquiv n).symm r)
      ((varEquiv n).symm v) := by
  rw [rowEquiv_symm_local hn r hlo hhi]
  have hquota := Nat.not_lt_of_ge hlo
  by_cases hv : v.val < n * n
  · rw [varEquiv_symm_corrected hn v hv]
    let entry := (r.val - n * 4) / 3
    have hentry : entry < n * n := by dsimp [entry]; omega
    let i : Fin n := ⟨entry / n, (Nat.div_lt_iff_lt_mul hn).2 hentry⟩
    let g : Fin n := ⟨entry % n, Nat.mod_lt _ hn⟩
    have hindex : i.val * n + g.val = entry := by
      simpa [i, g, Nat.mul_comm] using Nat.div_add_mod entry n
    have hallow : allowedNumeric allowed entry = allowed i g := by
      rw [← hindex, allowedNumeric_entry]
    simp [matrixNumericCode, matrixCode, hquota, hhi, Nat.not_le_of_gt hv,
      Fin.ext_iff, divAndMod_eq_iff, entry, i, g] at hallow ⊢
    rw [hallow]
  · have hslack := Nat.le_of_not_gt hv
    rw [varEquiv_symm_slack hn v hslack]
    by_cases hsame : v.val - n * n = (r.val - n * 4) / 3 <;>
      by_cases hkind : (r.val - n * 4) % 3 = 0 <;>
      simp [matrixNumericCode, matrixCode, hquota, hhi, hslack, Fin.ext_iff,
        ← and_assoc, divAndMod_eq_iff, hsame, hkind]

/-- The final distance-budget row reads only slack variables. -/
theorem matrixNumericCode_distance {n : ℕ}
    (hn : 0 < n)
    (allowed : Fin n → Fin n → Bool)
    (r : Fin (Fintype.card (Constraint n)))
    (v : Fin (Fintype.card (Variable n)))
    (hlo : n * 4 + (n * n) * 3 ≤ r.val) :
    matrixNumericCode n r.val v.val
      (allowedNumeric allowed) =
    matrixCode allowed
      ((rowEquiv n).symm r)
      ((varEquiv n).symm v) := by
  rw [rowEquiv_symm_distance r hlo]
  have hquota : ¬ r.val < n * 4 := by omega
  have hlocal := Nat.not_lt_of_ge hlo
  by_cases hv : v.val < n * n
  · rw [varEquiv_symm_corrected hn v hv]
    simp [matrixNumericCode, matrixCode, hquota, hlocal, Nat.not_le_of_gt hv]
  · have hslack := Nat.le_of_not_gt hv
    rw [varEquiv_symm_slack hn v hslack]
    simp [matrixNumericCode, matrixCode, hquota, hlocal, hslack]

/-- Every numeric matrix coordinate matches the exact program. -/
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
  by_cases hquota : r.val < n * 4
  · exact matrixNumericCode_quota hn allowed r v hquota
  · by_cases hlocal :
        r.val < n * 4 + (n * n) * 3
    · exact matrixNumericCode_local hn allowed r v
        (by omega) hlocal
    · exact matrixNumericCode_distance hn allowed r v
        (by omega)

/-- Numeric right-side codes coincide with typed descriptors. -/
theorem boundNumericCode_value {n : ℕ}
    (hn : 0 < n)
    (r : Fin (Fintype.card (Constraint n))) :
    (let n2 := n * n
     if r.val < n * 4 then
       if r.val % 4 = 0 ∨ r.val % 4 = 2 then
         (⟨1, 0, 0⟩ : ComparisonLaxNumericCode)
       else ⟨2, 0, 0⟩
     else if r.val < n * 4 + n2 * 3 then
       let offset := r.val - n * 4
       if offset % 3 = 0 then ⟨0, 0, 0⟩
       else ⟨3, offset / 3,
         if offset % 3 = 1 then 0 else 1⟩
     else ⟨3, n2, 0⟩) =
      boundCode ((rowEquiv n).symm r) := by
  by_cases hquota : r.val < n * 4
  · rw [rowEquiv_symm_quota r hquota]
    simp [boundCode, hquota]
  · by_cases hlocal :
        r.val < n * 4 + (n * n) * 3
    · rw [rowEquiv_symm_local hn r
        (by omega) hlocal]
      simp [boundCode, hquota, hlocal,
        Nat.div_add_mod, Nat.mul_comm]
    · rw [rowEquiv_symm_distance r (by omega)]
      simp [boundCode, hquota, hlocal]

/-- The flat numeric selector is the typed LP descriptor at every
valid wire cursor. -/
theorem flatNumericCode_value {n : ℕ}
    (hn : 0 < n)
    (allowed : Fin n → Fin n → Bool)
    (t : Fin (entryCount n)) :
    flatNumericCode n t.val
      (allowedNumeric allowed) =
    flatCode allowed t := by
  have hrows : n * 4 + n * n * 3 + 1 = Fintype.card (Constraint n) := by
    rw [row_card]
    omega
  have hcols : n * n + n * n = Fintype.card (Variable n) := (var_card n).symm
  unfold flatNumericCode flatCode
  dsimp only
  rw [hrows, hcols]
  by_cases hmat : t.val < Fintype.card (Constraint n) * Fintype.card (Variable n)
  · simp only [if_pos hmat, dif_pos hmat]
    let k : Fin (Fintype.card (Constraint n) * Fintype.card (Variable n)) := ⟨t.val, hmat⟩
    exact matrixNumericCode_value hn allowed k.divNat k.modNat
  · by_cases hb : t.val < Fintype.card (Constraint n) * Fintype.card (Variable n) +
        Fintype.card (Constraint n)
    · simp only [if_neg hmat, dif_neg hmat, if_pos hb, dif_pos hb]
      let r : Fin (Fintype.card (Constraint n)) :=
        ⟨t.val - Fintype.card (Constraint n) * Fintype.card (Variable n), by omega⟩
      exact boundNumericCode_value hn r
    · simp only [if_neg hmat, dif_neg hmat, if_neg hb, dif_neg hb, objectiveCode]

end SupportCorrectionLP
end FairDivision.FE.Hardness
