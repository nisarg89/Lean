import Mathlib

/-!
# Counting supported assignments

A combinatorial part of `lem:generic-tight-graphs` in the FE manuscript:
if each item has a nonempty set of permissible recipients, then the number
of supported assignments is at most exponential in the total extra choices.
The generic perturbation proof must separately establish the bound `2n-2`
on those extra choices.
-/

set_option autoImplicit false

namespace FairDivision.FE

private theorem card_le_two_pow_pred (k : ℕ) (hk : 1 ≤ k) :
    k ≤ 2 ^ (k - 1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_eq_add_one, add_tsub_cancel_right]
  induction q with
  | zero => norm_num
  | succ q ih =>
      calc
        q + 1 + 1 ≤ 2 * (q + 1) := by omega
        _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 (ih (by omega))
        _ = 2 ^ (q + 1) := by ring

/-- All functions that assign each item to a permitted recipient. -/
def supportedAssignments {n m : ℕ} (T : Fin m → Finset (Fin n)) :
    Finset (Fin m → Fin n) := Fintype.piFinset T

/-- The number of supported assignments is bounded by the total number of
additional recipient choices. -/
theorem supportedAssignments_card_le {n m : ℕ}
    (T : Fin m → Finset (Fin n))
    (hne : ∀ g, (T g).Nonempty) :
    (supportedAssignments T).card ≤
      2 ^ (∑ g : Fin m, ((T g).card - 1)) := by
  classical
  simp only [supportedAssignments, Fintype.card_piFinset]
  calc
    (∏ g : Fin m, (T g).card) ≤
        ∏ g : Fin m, 2 ^ ((T g).card - 1) := by
          apply Finset.prod_le_prod
          intro g _
          exact card_le_two_pow_pred _ (Finset.card_pos.mpr (hne g))
    _ = 2 ^ (∑ g : Fin m, ((T g).card - 1)) := by
      exact Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin m))
        (fun g => (T g).card - 1) (2 : ℕ)

/-- The bound used once the generic-perturbation lemma proves that at most
`2n-2` extra choices remain. -/
theorem supportedAssignments_card_le_of_sparse {n m : ℕ}
    (T : Fin m → Finset (Fin n))
    (hne : ∀ g, (T g).Nonempty)
    (hsparse : (∑ g : Fin m, ((T g).card - 1)) ≤ 2 * n - 2) :
    (supportedAssignments T).card ≤ 2 ^ (2 * n - 2) := by
  exact (supportedAssignments_card_le T hne).trans
    (Nat.pow_le_pow_right (by omega : 0 < 2) hsparse)

end FairDivision.FE
