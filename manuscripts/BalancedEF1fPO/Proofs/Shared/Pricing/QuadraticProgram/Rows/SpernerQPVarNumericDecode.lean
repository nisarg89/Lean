import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTOutputIndices
import Mathlib.Tactic

/-!
# Three numeric FE QP coordinate blocks

The costed KKT selector sees a coordinate number rather than a sum-type
constructor. These formulas cover the potential, price, and positive-part
blocks in the precise array order used by the query reader.


-/

set_option autoImplicit false

namespace FairDivision.FE

private def V (n m : ℕ) := n + (m + n)
private def e (n m : ℕ) := spernerQPVarFinEquiv n m

theorem spernerQPVar_positiveXi_index {n m : ℕ} (i : Fin n) :
    ((e n m) (.positiveXi i)).val = n + m + i.val := by
  simp [e, spernerQPVarFinEquiv, spernerQPVarSumEquiv,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.val_castAdd, Fin.val_natAdd] <;> omega

private theorem inverse_at {n m : ℕ}
    (col : SpernerQPVar n m) (k : Fin (V n m))
    (h : ((e n m) col).val = k.val) :
    (e n m).symm k = col := by
  have he : (e n m) col = k := Fin.ext h
  simpa [he] using (e n m).symm_apply_apply col

theorem spernerQPVar_decode_xi {n m : ℕ} (i : Fin n) :
    (e n m).symm ⟨i.val, by
      rw [← spernerQPVar_xi_index]
      exact ((e n m) (.xi i)).isLt⟩ = .xi i := by
  apply inverse_at
  exact spernerQPVar_xi_index i

theorem spernerQPVar_decode_price {n m : ℕ} (g : Fin m) :
    (e n m).symm ⟨n + g.val, by
      rw [← spernerQPVar_price_index]
      exact ((e n m) (.price g)).isLt⟩ = .price g := by
  apply inverse_at
  exact spernerQPVar_price_index g

theorem spernerQPVar_decode_positiveXi {n m : ℕ} (i : Fin n) :
    (e n m).symm ⟨n + m + i.val, by
      rw [← spernerQPVar_positiveXi_index]
      exact ((e n m) (.positiveXi i)).isLt⟩ = .positiveXi i := by
  apply inverse_at
  exact spernerQPVar_positiveXi_index i

theorem spernerQPVar_numeric_cases (n m : ℕ) (j : Fin (V n m)) :
    (∃ i : Fin n, j.val = i.val) ∨
    (∃ g : Fin m, j.val = n + g.val) ∨
    (∃ i : Fin n, j.val = n + m + i.val) := by
  have hj : j.val < n + m + n := by
    simpa [V, Nat.add_assoc] using j.isLt
  by_cases h₁ : j.val < n
  · exact Or.inl ⟨⟨j.val, h₁⟩, rfl⟩
  by_cases h₂ : j.val < n + m
  · refine Or.inr (Or.inl ⟨⟨j.val-n,by omega⟩,?_⟩)
    change j.val=n+(j.val-n)
    omega
  · refine Or.inr (Or.inr ⟨⟨j.val-(n+m),by omega⟩,?_⟩)
    change j.val=n+m+(j.val-(n+m))
    omega

end FairDivision.FE
