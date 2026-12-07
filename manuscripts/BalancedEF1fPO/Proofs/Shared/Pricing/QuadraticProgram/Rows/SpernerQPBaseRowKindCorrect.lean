import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowKindRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPRowNumericLayout
import Mathlib.Tactic
import Lax109476Proofs.RamMatrixStorage

/-!
# FE row-family selector agrees with manuscript constructors

The costed endpoint comparison chooses the correct family number and
zero-based local index for each of the eight finite row constructors.
This bridge lets the constant and rational selector branches use the
literal row coefficients and RHS functions.


-/

set_option autoImplicit false

namespace FairDivision.FE

open SpernerQPBaseRowKindRAM

theorem spernerQPBaseRowKind_dual {n m : ℕ}
    (i : Fin n) (g : Fin m) :
    baseKind n m ((spernerQPRowFinEquiv n m) (.dual i g)).val = 0 ∧
      baseLocal n m ((spernerQPRowFinEquiv n m) (.dual i g)).val =
        g.val + m * i.val := by
  have hRow : ((spernerQPRowFinEquiv n m) (.dual i g)).val =
      g.val + m * i.val :=
    spernerQPRow_dual_index i g
  have hlt : g.val + m * i.val < n * m := by
    simpa [Nat.add_comm, Nat.mul_comm] using
      (Lax109476Proofs.RamMatrixStorage.row_index_lt i g)
  rw [hRow]
  simp [baseKind, baseLocal, e0, hlt]

theorem spernerQPBaseRowKind_xiLower {n m : ℕ}
    (i : Fin n) :
    baseKind n m ((spernerQPRowFinEquiv n m) (.xiLower i)).val = 1 ∧
      baseLocal n m ((spernerQPRowFinEquiv n m) (.xiLower i)).val = i.val := by
  have hRow : ((spernerQPRowFinEquiv n m) (.xiLower i)).val =
      n * m + i.val :=
    spernerQPRow_xiLower_index i
  have hBound : i.val < n := i.isLt
  have h0 : ¬ (n * m + i.val < e0 n m) := by
    dsimp only [e0]
    omega
  have h1 : n * m + i.val < e1 n m := by
    dsimp only [e1, e0]
    omega
  rw [hRow]
  clear hRow
  constructor
  · unfold baseKind
    rw [ite_eq_right h0, ite_eq_left h1]
  · unfold baseLocal
    rw [ite_eq_right h0, ite_eq_left h1]
    dsimp only [e0]
    omega

theorem spernerQPBaseRowKind_xiUpper {n m : ℕ}
    (i : Fin n) :
    baseKind n m ((spernerQPRowFinEquiv n m) (.xiUpper i)).val = 2 ∧
      baseLocal n m ((spernerQPRowFinEquiv n m) (.xiUpper i)).val = i.val := by
  have hRow : ((spernerQPRowFinEquiv n m) (.xiUpper i)).val =
      n * m + n + i.val :=
    spernerQPRow_xiUpper_index i
  have hBound : i.val < n := i.isLt
  have h0 : ¬ (n * m + n + i.val < e0 n m) := by
    dsimp only [e0]
    omega
  have h1 : ¬ (n * m + n + i.val < e1 n m) := by
    dsimp only [e1, e0]
    omega
  have h2 : n * m + n + i.val < e2 n m := by
    dsimp only [e2, e1, e0]
    omega
  rw [hRow]
  clear hRow
  constructor
  · unfold baseKind
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
  · unfold baseLocal
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
    dsimp only [e1, e0]
    omega

theorem spernerQPBaseRowKind_priceLower {n m : ℕ}
    (g : Fin m) :
    baseKind n m ((spernerQPRowFinEquiv n m) (.priceLower g)).val = 3 ∧
      baseLocal n m ((spernerQPRowFinEquiv n m) (.priceLower g)).val = g.val := by
  have hRow : ((spernerQPRowFinEquiv n m) (.priceLower g)).val =
      n * m + 2 * n + g.val :=
    spernerQPRow_priceLower_index g
  have hBound : g.val < m := g.isLt
  have h0 : ¬ (n * m + 2 * n + g.val < e0 n m) := by
    dsimp only [e0]
    omega
  have h1 : ¬ (n * m + 2 * n + g.val < e1 n m) := by
    dsimp only [e1, e0]
    omega
  have h2 : ¬ (n * m + 2 * n + g.val < e2 n m) := by
    dsimp only [e2, e1, e0]
    omega
  have h3 : n * m + 2 * n + g.val < e3 n m := by
    dsimp only [e3, e2, e1, e0]
    omega
  rw [hRow]
  clear hRow
  constructor
  · unfold baseKind
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  · unfold baseLocal
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    dsimp only [e2, e1, e0]
    omega

theorem spernerQPBaseRowKind_priceUpper {n m : ℕ}
    (g : Fin m) :
    baseKind n m ((spernerQPRowFinEquiv n m) (.priceUpper g)).val = 4 ∧
      baseLocal n m ((spernerQPRowFinEquiv n m) (.priceUpper g)).val = g.val := by
  have hRow : ((spernerQPRowFinEquiv n m) (.priceUpper g)).val =
      n * m + 2 * n + m + g.val :=
    spernerQPRow_priceUpper_index g
  have hBound : g.val < m := g.isLt
  have h0 : ¬ (n * m + 2 * n + m + g.val < e0 n m) := by
    dsimp only [e0]
    omega
  have h1 : ¬ (n * m + 2 * n + m + g.val < e1 n m) := by
    dsimp only [e1, e0]
    omega
  have h2 : ¬ (n * m + 2 * n + m + g.val < e2 n m) := by
    dsimp only [e2, e1, e0]
    omega
  have h3 : ¬ (n * m + 2 * n + m + g.val < e3 n m) := by
    dsimp only [e3, e2, e1, e0]
    omega
  have h4 : n * m + 2 * n + m + g.val < e4 n m := by
    dsimp only [e4, e3, e2, e1, e0]
    omega
  rw [hRow]
  clear hRow
  constructor
  · unfold baseKind
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
  · unfold baseLocal
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
    dsimp only [e3, e2, e1, e0]
    omega

theorem spernerQPBaseRowKind_positiveLower {n m : ℕ}
    (i : Fin n) :
    baseKind n m ((spernerQPRowFinEquiv n m) (.positiveLower i)).val = 5 ∧
      baseLocal n m ((spernerQPRowFinEquiv n m) (.positiveLower i)).val = i.val := by
  have hRow : ((spernerQPRowFinEquiv n m) (.positiveLower i)).val =
      n * m + 2 * n + 2 * m + i.val :=
    spernerQPRow_positiveLower_index i
  have hBound : i.val < n := i.isLt
  have h0 : ¬ (n * m + 2 * n + 2 * m + i.val < e0 n m) := by
    dsimp only [e0]
    omega
  have h1 : ¬ (n * m + 2 * n + 2 * m + i.val < e1 n m) := by
    dsimp only [e1, e0]
    omega
  have h2 : ¬ (n * m + 2 * n + 2 * m + i.val < e2 n m) := by
    dsimp only [e2, e1, e0]
    omega
  have h3 : ¬ (n * m + 2 * n + 2 * m + i.val < e3 n m) := by
    dsimp only [e3, e2, e1, e0]
    omega
  have h4 : ¬ (n * m + 2 * n + 2 * m + i.val < e4 n m) := by
    dsimp only [e4, e3, e2, e1, e0]
    omega
  have h5 : n * m + 2 * n + 2 * m + i.val < e5 n m := by
    dsimp only [e5, e4, e3, e2, e1, e0]
    omega
  rw [hRow]
  clear hRow
  constructor
  · unfold baseKind
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
  · unfold baseLocal
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
    dsimp only [e4, e3, e2, e1, e0]
    omega

theorem spernerQPBaseRowKind_positiveUpper {n m : ℕ}
    (i : Fin n) :
    baseKind n m ((spernerQPRowFinEquiv n m) (.positiveUpper i)).val = 6 ∧
      baseLocal n m ((spernerQPRowFinEquiv n m) (.positiveUpper i)).val = i.val := by
  have hRow : ((spernerQPRowFinEquiv n m) (.positiveUpper i)).val =
      n * m + 3 * n + 2 * m + i.val :=
    spernerQPRow_positiveUpper_index i
  have hBound : i.val < n := i.isLt
  have h0 : ¬ (n * m + 3 * n + 2 * m + i.val < e0 n m) := by
    dsimp only [e0]
    omega
  have h1 : ¬ (n * m + 3 * n + 2 * m + i.val < e1 n m) := by
    dsimp only [e1, e0]
    omega
  have h2 : ¬ (n * m + 3 * n + 2 * m + i.val < e2 n m) := by
    dsimp only [e2, e1, e0]
    omega
  have h3 : ¬ (n * m + 3 * n + 2 * m + i.val < e3 n m) := by
    dsimp only [e3, e2, e1, e0]
    omega
  have h4 : ¬ (n * m + 3 * n + 2 * m + i.val < e4 n m) := by
    dsimp only [e4, e3, e2, e1, e0]
    omega
  have h5 : ¬ (n * m + 3 * n + 2 * m + i.val < e5 n m) := by
    dsimp only [e5, e4, e3, e2, e1, e0]
    omega
  have h6 : n * m + 3 * n + 2 * m + i.val < e6 n m := by
    dsimp only [e6, e5, e4, e3, e2, e1, e0]
    omega
  rw [hRow]
  clear hRow
  constructor
  · unfold baseKind
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6]
  · unfold baseLocal
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6]
    dsimp only [e5, e4, e3, e2, e1, e0]
    omega

theorem spernerQPBaseRowKind_positiveAboveXi {n m : ℕ}
    (i : Fin n) :
    baseKind n m ((spernerQPRowFinEquiv n m) (.positiveAboveXi i)).val = 7 ∧
      baseLocal n m ((spernerQPRowFinEquiv n m) (.positiveAboveXi i)).val = i.val := by
  have hRow : ((spernerQPRowFinEquiv n m) (.positiveAboveXi i)).val =
      n * m + 4 * n + 2 * m + i.val :=
    spernerQPRow_positiveAboveXi_index i
  have hBound : i.val < n := i.isLt
  have h0 : ¬ (n * m + 4 * n + 2 * m + i.val < e0 n m) := by
    dsimp only [e0]
    omega
  have h1 : ¬ (n * m + 4 * n + 2 * m + i.val < e1 n m) := by
    dsimp only [e1, e0]
    omega
  have h2 : ¬ (n * m + 4 * n + 2 * m + i.val < e2 n m) := by
    dsimp only [e2, e1, e0]
    omega
  have h3 : ¬ (n * m + 4 * n + 2 * m + i.val < e3 n m) := by
    dsimp only [e3, e2, e1, e0]
    omega
  have h4 : ¬ (n * m + 4 * n + 2 * m + i.val < e4 n m) := by
    dsimp only [e4, e3, e2, e1, e0]
    omega
  have h5 : ¬ (n * m + 4 * n + 2 * m + i.val < e5 n m) := by
    dsimp only [e5, e4, e3, e2, e1, e0]
    omega
  have h6 : ¬ (n * m + 4 * n + 2 * m + i.val < e6 n m) := by
    dsimp only [e6, e5, e4, e3, e2, e1, e0]
    omega
  rw [hRow]
  clear hRow
  constructor
  · unfold baseKind
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
  · unfold baseLocal
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
    dsimp only [e6, e5, e4, e3, e2, e1, e0]
    omega

end FairDivision.FE
