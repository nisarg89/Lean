import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPIndex
import Mathlib.Tactic

/-!
# Inverting the physical common-LP row and column codes

The fixed query classifier uses numeric bank ranges.  These lemmas
show that those ranges are exactly the constructors of the structured
finite row and variable types used by the solver program.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

/-- The first row bank consists of buyer quota rows. -/
theorem rowEquiv_symm_agent {A : ℕ}
    (r : Fin (Fintype.card (CommonLPRow A)))
    (hr : r.val < A) :
    (rowEquiv A).symm r =
      .inl (.inl (⟨r.val, hr⟩ : Fin A)) := by
  let i : Fin A := ⟨r.val, hr⟩
  have hforward :
      (rowEquiv A) (.inl (.inl i)) = r := by
    apply Fin.ext
    simpa [i] using agentRow_index A i
  calc
    (rowEquiv A).symm r =
        (rowEquiv A).symm
          ((rowEquiv A) (.inl (.inl i))) := by rw [hforward]
    _ = .inl (.inl i) := by simp

/-- The second row bank consists of good quota rows. -/
theorem rowEquiv_symm_good {A : ℕ}
    (r : Fin (Fintype.card (CommonLPRow A)))
    (hlo : A ≤ r.val) (hhi : r.val < 2 * A) :
    (rowEquiv A).symm r =
      .inl (.inr
        (⟨r.val - A, by omega⟩ : Fin A)) := by
  let g : Fin A := ⟨r.val - A, by omega⟩
  have hforward : (rowEquiv A) (.inl (.inr g)) = r := by
    apply Fin.ext
    rw [goodRow_index]
    dsimp [g]
    omega
  calc
    (rowEquiv A).symm r =
        (rowEquiv A).symm
          ((rowEquiv A) (.inl (.inr g))) := by rw [hforward]
    _ = .inl (.inr g) := by simp

/-- The last row bank consists of common-gain inequalities. -/
theorem rowEquiv_symm_gain {A : ℕ}
    (r : Fin (Fintype.card (CommonLPRow A)))
    (hlo : 2 * A ≤ r.val) :
    (rowEquiv A).symm r =
      .inr (⟨r.val - 2 * A, by
        have ht : r.val < 3 * A := by
          calc r.val < Fintype.card (CommonLPRow A) := r.isLt
            _ = 3 * A := row_card A
        omega⟩ : Fin A) := by
  let i : Fin A := ⟨r.val - 2 * A, by
    have ht : r.val < 3 * A := by
      calc r.val < Fintype.card (CommonLPRow A) := r.isLt
        _ = 3 * A := row_card A
    omega⟩
  have hforward : (rowEquiv A) (.inr i) = r := by
    apply Fin.ext
    rw [gainRow_index]
    dsimp [i]
    omega
  calc
    (rowEquiv A).symm r =
        (rowEquiv A).symm
          ((rowEquiv A) (.inr i)) := by rw [hforward]
    _ = .inr i := by simp

/-- The first `A²` variable columns are row-major allocation entries. -/
theorem varEquiv_symm_allocation {A : ℕ}
    (hA : 0 < A)
    (v : Fin (Fintype.card (CommonLPVar A)))
    (hv : v.val < A * A) :
    (varEquiv A).symm v =
      .inl
        ((⟨v.val / A,
            (Nat.div_lt_iff_lt_mul hA).2 hv⟩ : Fin A),
         (⟨v.val % A, Nat.mod_lt _ hA⟩ : Fin A)) := by
  let i : Fin A :=
    ⟨v.val / A, (Nat.div_lt_iff_lt_mul hA).2 hv⟩
  let g : Fin A := ⟨v.val % A, Nat.mod_lt _ hA⟩
  have hforward : (varEquiv A) (.inl (i, g)) = v := by
    apply Fin.ext
    rw [allocationVar_index]
    dsimp [i, g]
    simpa only [Nat.mul_comm] using Nat.div_add_mod v.val A
  calc
    (varEquiv A).symm v =
        (varEquiv A).symm
          ((varEquiv A) (.inl (i, g))) := by rw [hforward]
    _ = .inl (i, g) := by simp

/-- The first gain column is the negative split variable. -/
theorem varEquiv_symm_negativeGain {A : ℕ}
    (v : Fin (Fintype.card (CommonLPVar A)))
    (hv : v.val = A * A) :
    (varEquiv A).symm v = .inr false := by
  have hforward : (varEquiv A) (.inr false) = v := by
    apply Fin.ext
    rw [gainVar_index]
    simpa [finTwoEquiv] using hv.symm
  calc
    (varEquiv A).symm v =
        (varEquiv A).symm
          ((varEquiv A) (.inr false)) := by rw [hforward]
    _ = .inr false := by simp

/-- The final gain column is the positive split variable. -/
theorem varEquiv_symm_positiveGain {A : ℕ}
    (v : Fin (Fintype.card (CommonLPVar A)))
    (hv : v.val = A * A + 1) :
    (varEquiv A).symm v = .inr true := by
  have hforward : (varEquiv A) (.inr true) = v := by
    apply Fin.ext
    rw [gainVar_index]
    simpa [finTwoEquiv] using hv.symm
  calc
    (varEquiv A).symm v =
        (varEquiv A).symm
          ((varEquiv A) (.inr true)) := by rw [hforward]
    _ = .inr true := by simp

end RationalCommonLP
end FairDivision.FE.Hardness
