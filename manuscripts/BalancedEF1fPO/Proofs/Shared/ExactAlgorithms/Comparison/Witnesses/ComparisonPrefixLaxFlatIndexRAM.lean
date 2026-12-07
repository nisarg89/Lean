import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxQueryWriter
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Arithmetic flat-array position decoder for comparison LP entries

The Lax wire format is matrix row-major, then RHS, then objective.
This constant-depth command maps the current flat cursor to a segment
and a row or column index.  It has no dependence on the number of
comparison faces or on a generated branch tree.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- 0=matrix, 1=RHS, 2=objective. -/
def comparisonLaxFlatSegment (rows cols t : ℕ) : ℕ :=
  if t < rows * cols then 0
  else if t < rows * cols + rows then 1 else 2

def comparisonLaxFlatRow (rows cols t : ℕ) : ℕ :=
  if t < rows * cols then t / cols
  else t - rows * cols

def comparisonLaxFlatColumn (rows cols t : ℕ) : ℕ :=
  if t < rows * cols then t % cols
  else t - (rows * cols + rows)

/-- The actual quotient and remainder, written with subtraction to
match IMP+'s integer arithmetic. -/
def comparisonLaxFlatIndexRAM : Com :=
  .ite (.lt (.var "build.i")
      (.mul (.var "fe.rows") (.var "fe.split")))
    (.seq (.assign "fe.segment" (.lit 0))
      (.seq (.assign "fe.row"
        (.div (.var "build.i") (.var "fe.split")))
        (.assign "fe.col"
          (.sub (.var "build.i")
            (.mul (.var "fe.row") (.var "fe.split"))))))
    (.ite (.lt (.var "build.i")
        (.add (.mul (.var "fe.rows") (.var "fe.split"))
          (.var "fe.rows")))
      (.seq (.assign "fe.segment" (.lit 1))
        (.assign "fe.row"
          (.sub (.var "build.i")
            (.mul (.var "fe.rows") (.var "fe.split")))))
      (.seq (.assign "fe.segment" (.lit 2))
        (.assign "fe.col"
          (.sub (.var "build.i")
            (.add (.mul (.var "fe.rows") (.var "fe.split"))
              (.var "fe.rows"))))))

/-- Every flat index falls in exactly one of the three valid ranges. -/
theorem comparisonLaxFlatPosition_ranges
    (rows cols t : ℕ) (hcols : 0 < cols)
    (ht : t < rows * cols + rows + cols) :
    (t < rows * cols ∧ t / cols < rows ∧ t % cols < cols) ∨
    (rows * cols ≤ t ∧ t < rows * cols + rows ∧
      t - rows * cols < rows) ∨
    (rows * cols + rows ≤ t ∧
      t - (rows * cols + rows) < cols) := by
  by_cases hA : t < rows * cols
  · exact Or.inl ⟨hA, (Nat.div_lt_iff_lt_mul hcols).2 hA,
      Nat.mod_lt _ hcols⟩
  · by_cases hB : t < rows * cols + rows
    · exact Or.inr (Or.inl ⟨by omega, hB, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- The flat decoder only produces an entry count, a quotient no larger
than its cursor, or a product no larger than that cursor. Its necessary
width guard is therefore linear in the flat entry count. -/
theorem comparisonLaxFlatIndexRAM_linear_spec
    (B rows cols t : ℕ)
    (hB : 3 < B) (hcols : 0 < cols)
    (hWidth : rows * cols + rows + cols + 3 < B)
    (ht : t < rows * cols + rows + cols) :
    Spec B
      (fun σ => σ.vars "build.i" = t ∧
        σ.vars "fe.rows" = rows ∧
        σ.vars "fe.split" = cols)
      comparisonLaxFlatIndexRAM
      (fun _ τ => τ.vars "fe.segment" =
          comparisonLaxFlatSegment rows cols t ∧
        (t < rows * cols →
          τ.vars "fe.row" = t / cols ∧
          τ.vars "fe.col" = t % cols) ∧
        (rows * cols ≤ t ∧ t < rows * cols + rows →
          τ.vars "fe.row" = t - rows * cols) ∧
        (rows * cols + rows ≤ t →
          τ.vars "fe.col" =
            t - (rows * cols + rows)))
      70 := by
  intro σ ⟨hCursor, hRows, hCols⟩
  have hRanges := comparisonLaxFlatPosition_ranges
    rows cols t hcols ht
  have hQuotient := Nat.div_le_self t cols
  have hQuotientProduct := Nat.div_mul_le_self t cols
  have htB : t < B := by omega
  have hRowsB : rows < B := by omega
  have hColsB : cols < B := by omega
  have hProductB : rows * cols < B := by omega
  have hOffsetB : rows * cols + rows < B := by omega
  have hQuotientB : t / cols < B := hQuotient.trans_lt htB
  have hQuotientProductB : (t / cols) * cols < B :=
    hQuotientProduct.trans_lt htB
  have hRemainderB : t - (t / cols) * cols < B :=
    (Nat.sub_le _ _).trans_lt htB
  have hRemainder : t - (t / cols) * cols = t % cols := by
    simpa only [Nat.mul_comm] using
      (Nat.mod_eq_sub_mul_div (x := t) (k := cols)).symm
  run_vcg
  all_goals simp_all [comparisonLaxFlatIndexRAM,
    comparisonLaxFlatSegment,
    comparisonLaxFlatRow,
    comparisonLaxFlatColumn,
    Bop.apply_add, Bop.apply_sub,
    Bop.apply_mul, Bop.apply_div, hRemainder, Env.setVar]
  all_goals try split_ifs at *
  all_goals omega

/-- Constant-depth physical segment decoding.  A quadratic width
cap safely contains every intermediate product and offset. -/
theorem comparisonLaxFlatIndexRAM_spec
    (B rows cols t : ℕ)
    (hB : 3 < B) (hcols : 0 < cols)
    (hWidth : (rows * cols + rows + cols + 3) ^ 2 < B)
    (ht : t < rows * cols + rows + cols) :
    Spec B
      (fun σ => σ.vars "build.i" = t ∧
        σ.vars "fe.rows" = rows ∧
        σ.vars "fe.split" = cols)
      comparisonLaxFlatIndexRAM
      (fun _ τ => τ.vars "fe.segment" =
          comparisonLaxFlatSegment rows cols t ∧
        (t < rows * cols →
          τ.vars "fe.row" = t / cols ∧
          τ.vars "fe.col" = t % cols) ∧
        (rows * cols ≤ t ∧ t < rows * cols + rows →
          τ.vars "fe.row" = t - rows * cols) ∧
        (rows * cols + rows ≤ t →
          τ.vars "fe.col" =
            t - (rows * cols + rows)))
      70 := by
  have hLinear : rows * cols + rows + cols + 3 < B :=
    (Nat.le_self_pow (n := 2) (by decide : (2 : ℕ) ≠ 0)
      (rows * cols + rows + cols + 3)).trans_lt hWidth
  exact comparisonLaxFlatIndexRAM_linear_spec B rows cols t hB hcols hLinear ht

end FairDivision.FE
