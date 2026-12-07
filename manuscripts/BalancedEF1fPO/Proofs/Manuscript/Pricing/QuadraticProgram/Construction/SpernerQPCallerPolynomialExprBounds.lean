import BalancedEF1fPO.Proofs.Manuscript.Pricing.QuadraticProgram.Construction.SpernerQPCallerPolynomialExprRAM
import Mathlib.Tactic

/-!
# Uniform syntactic word cap for fixed natural expression trees

The upper bound charges one extra word at each leaf and multiplication
node, so it bounds every child even when the actual product is zero.
This turns each finite `NatExpr.Fits` obligation into one polynomial
cap inequality plus the bounds on the registers read by that expression.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPCallerPolynomialExprRAM.NatExpr

open Lax808846Proofs.Imp

def RegsLe (M : ℕ) (σ : Env) : NatExpr → Prop
  | .lit _ => True
  | .reg x => σ.vars x ≤ M
  | .add e f => RegsLe M σ e ∧ RegsLe M σ f
  | .mul e f => RegsLe M σ e ∧ RegsLe M σ f

/-- A polynomial in M whose syntax is fixed by the source expression. -/
def syntacticUpper (M : ℕ) : NatExpr → ℕ
  | .lit n => n + 1
  | .reg _ => M + 1
  | .add e f => syntacticUpper M e + syntacticUpper M f + 1
  | .mul e f => (syntacticUpper M e + 1) *
      (syntacticUpper M f + 1)

theorem syntacticUpper_pos (M : ℕ) (e : NatExpr) :
    0 < e.syntacticUpper M := by
  induction e with
  | lit n => simp [syntacticUpper]
  | reg x => simp [syntacticUpper]
  | add e f he hf =>
      simp only [syntacticUpper]
      omega
  | mul e f he hf =>
      simp only [syntacticUpper]
      positivity

theorem value_le_syntacticUpper (M : ℕ) (σ : Env)
    (e : NatExpr) (h : e.RegsLe M σ) :
    e.value σ ≤ e.syntacticUpper M := by
  induction e with
  | lit n => simp [value, syntacticUpper]
  | reg x =>
      simpa [value, syntacticUpper, RegsLe] using
        Nat.le_succ_of_le h
  | add e f he hf =>
      rcases h with ⟨ha, hb⟩
      simp only [value, syntacticUpper]
      have he' := he ha
      have hf' := hf hb
      omega
  | mul e f he hf =>
      rcases h with ⟨ha, hb⟩
      simp only [value, syntacticUpper]
      have he' := he ha
      have hf' := hf hb
      nlinarith

/-- The single cap inequality controls all intermediate bounded-RAM
expression evaluations. -/
theorem Fits_of_syntacticUpper_lt (B M : ℕ)
    (σ : Env) (e : NatExpr)
    (h : e.RegsLe M σ)
    (hupper : e.syntacticUpper M < B) :
    e.Fits B σ := by
  induction e with
  | lit n =>
      simp only [syntacticUpper] at hupper
      simpa [Fits, syntacticUpper] using (show n < B by omega)
  | reg x =>
      have hx : σ.vars x < B := by
        simp only [RegsLe, syntacticUpper] at h hupper
        omega
      simpa [Fits] using hx
  | add e f he hf =>
      rcases h with ⟨ha, hb⟩
      have hEa : e.syntacticUpper M < B := by
        simp only [syntacticUpper] at hupper
        omega
      have hFb : f.syntacticUpper M < B := by
        simp only [syntacticUpper] at hupper
        omega
      exact ⟨he ha hEa, hf hb hFb,
        (show e.value σ + f.value σ < B by
          have hEa' := value_le_syntacticUpper M σ e ha
          have hFb' := value_le_syntacticUpper M σ f hb
          simp only [syntacticUpper] at hupper
          omega)⟩
  | mul e f he hf =>
      rcases h with ⟨ha, hb⟩
      have hEpos := syntacticUpper_pos M e
      have hFpos := syntacticUpper_pos M f
      have hEa : e.syntacticUpper M < B := by
        simp only [syntacticUpper] at hupper
        nlinarith
      have hFb : f.syntacticUpper M < B := by
        simp only [syntacticUpper] at hupper
        nlinarith
      exact ⟨he ha hEa, hf hb hFb,
        (show e.value σ * f.value σ < B by
          have hEa' := value_le_syntacticUpper M σ e ha
          have hFb' := value_le_syntacticUpper M σ f hb
          simp only [syntacticUpper] at hupper
          nlinarith)⟩


/-- The fixed expression size itself is an exponent controlling every
intermediate syntax-tree value. The proof only uses positive literals
and an input register ceiling. -/
def LiteralsLe (M : ℕ) : NatExpr → Prop
  | .lit n => n ≤ M
  | .reg _ => True
  | .add e f => LiteralsLe M e ∧ LiteralsLe M f
  | .mul e f => LiteralsLe M e ∧ LiteralsLe M f

theorem syntacticUpper_le_pow_codeSize (M : ℕ) (e : NatExpr)
    (hM : 2 ≤ M) (hlit : e.LiteralsLe M) :
    e.syntacticUpper M ≤ (M + 2) ^ e.code.size := by
  let A := M + 2
  have hA : 4 ≤ A := by dsimp [A]; omega
  induction e with
  | lit n =>
      simp only [LiteralsLe] at hlit
      simp [syntacticUpper, code, Expr.size, A]
      omega
  | reg x =>
      simp [syntacticUpper, code, Expr.size, A]
  | add e f he hf =>
      rcases hlit with ⟨hle, hlf⟩
      have hu := he hle
      have hv := hf hlf
      change e.syntacticUpper M ≤ A ^ e.code.size at hu
      change f.syntacticUpper M ≤ A ^ f.code.size at hv
      have hse : 0 < e.code.size := by
        cases e <;> simp [code, Expr.size]
      have hsf : 0 < f.code.size := by
        cases f <;> simp [code, Expr.size]
      have hAe : A ^ e.code.size ≤
          A ^ (e.code.size + f.code.size) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hAf : A ^ f.code.size ≤
          A ^ (e.code.size + f.code.size) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hPpos : 1 ≤ A ^ (e.code.size + f.code.size) := by
        exact Nat.one_le_pow (e.code.size + f.code.size) A (by omega)
      have hsum : e.syntacticUpper M + f.syntacticUpper M + 1 ≤
          3 * A ^ (e.code.size + f.code.size) := by omega
      have h3 : 3 * A ^ (e.code.size + f.code.size) ≤
          A ^ (e.code.size + f.code.size + 1) := by
        rw [pow_succ]
        simpa [Nat.mul_comm] using
          (Nat.mul_le_mul_right (A ^ (e.code.size + f.code.size))
            (by omega : 3 ≤ A))
      simpa [syntacticUpper, code, Expr.size,
        pow_succ, A, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hsum.trans h3
  | mul e f he hf =>
      rcases hlit with ⟨hle, hlf⟩
      have hu := he hle
      have hv := hf hlf
      change e.syntacticUpper M ≤ A ^ e.code.size at hu
      change f.syntacticUpper M ≤ A ^ f.code.size at hv
      have hAe : 1 ≤ A ^ e.code.size :=
        Nat.one_le_pow e.code.size A (by omega)
      have hAf : 1 ≤ A ^ f.code.size :=
        Nat.one_le_pow f.code.size A (by omega)
      have heplus : e.syntacticUpper M + 1 ≤
          2 * A ^ e.code.size := by omega
      have hfplus : f.syntacticUpper M + 1 ≤
          2 * A ^ f.code.size := by omega
      have hprod := Nat.mul_le_mul heplus hfplus
      have h4 : 4 * A ^ (e.code.size + f.code.size) ≤
          A ^ (e.code.size + f.code.size + 1) := by
        rw [pow_succ]
        simpa [Nat.mul_comm] using
          (Nat.mul_le_mul_right (A ^ (e.code.size + f.code.size))
            (by omega : 4 ≤ A))
      have hbound :
          (e.syntacticUpper M + 1) *
            (f.syntacticUpper M + 1) ≤
          A ^ (e.code.size + f.code.size + 1) := by
        calc
          _ ≤ (2 * A ^ e.code.size) *
              (2 * A ^ f.code.size) := hprod
          _ = 4 * A ^ (e.code.size + f.code.size) := by
            rw [pow_add]
            ring
          _ ≤ _ := h4
      simpa [syntacticUpper, code, Expr.size,
        A, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hbound

end FairDivision.FE.SpernerQPCallerPolynomialExprRAM.NatExpr
