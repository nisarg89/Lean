import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPNumericMeaning
import Mathlib.Tactic

/-!
# Physical Boolean support table for the source correction LP

The correction classifier reads one supported-edge bit only on the
support row.  The table has exactly `n²` cells in the same row-major
order as the rational allocation matrices.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open FairDivision.Finite

/-- Row-major allowed-edge bits, represented by machine words 0/1. -/
def allowedWordArray {n : ℕ}
    (allowed : Fin n → Fin n → Bool) : List ℕ :=
  List.ofFn (fun t : Fin (n * n) =>
    let ig := finProdFinEquiv.symm t
    if allowed ig.1 ig.2 then 1 else 0)

theorem allowedWordArray_length {n : ℕ}
    (allowed : Fin n → Fin n → Bool) :
    (allowedWordArray allowed).length = n * n := by
  simp [allowedWordArray]

theorem allowedWordArray_get {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (i g : Fin n) :
    (allowedWordArray allowed)[i.val * n + g.val]? =
      some (if allowed i g then 1 else 0) := by
  have hindex : (finProdFinEquiv (i, g)).val =
      i.val * n + g.val := by
    simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [← hindex, List.getElem?_eq_getElem (by
    simpa only [allowedWordArray_length] using (finProdFinEquiv (i, g)).isLt)]
  simp only [allowedWordArray, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

/-- Every support-table cell fits in a two-word machine alphabet. -/
theorem allowedWordArray_bound {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (j : ℕ) (hj : j < (allowedWordArray allowed).length) :
    (allowedWordArray allowed)[j] < 2 := by
  simp [allowedWordArray] at hj ⊢
  split_ifs <;> omega

/-- The numeric descriptor's Boolean support value is represented by
exactly the word read by the fixed classifier. -/
theorem allowedNumeric_word {n : ℕ}
    (hn : 0 < n)
    (allowed : Fin n → Fin n → Bool)
    (t : ℕ) (ht : t < n * n) :
    (allowedWordArray allowed)[t]? =
      some (if allowedNumeric allowed t then 1 else 0) := by
  let i : Fin n :=
    ⟨t / n, (Nat.div_lt_iff_lt_mul hn).2 ht⟩
  let g : Fin n := ⟨t % n, Nat.mod_lt _ hn⟩
  have hindex : t = i.val * n + g.val := by
    simpa only [i, g, Nat.mul_comm] using (Nat.div_add_mod t n).symm
  rw [hindex, allowedWordArray_get, allowedNumeric_entry]

end SupportCorrectionLP
end FairDivision.FE.Hardness
