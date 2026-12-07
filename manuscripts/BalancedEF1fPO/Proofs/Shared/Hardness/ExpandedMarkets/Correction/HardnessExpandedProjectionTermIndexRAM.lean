import FairDivision.Computation.Optimization.Convexity.IMPRemainder
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedProjectionTermOrder
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import Lax808846Proofs.Frame
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Calculate one physical address in the copied-allocation projection

A flat term cursor is divided by the number of contributing buyer
rows. The quotient selects the copied good; the remainder selects an
original buyer copy or an interpolation buyer. The resulting row-major
matrix address is the exact address used by the paper's finite sum.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048

namespace FairDivision.FE.Hardness
namespace ProjectionTermIndexRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Public dimensions and the source buyer-good pair being projected. -/
def Context {n k T : ℕ} (i g : Fin n) (σ : Env) : Prop :=
  σ.vars "fe.a" = expandedAgentCount n k T ∧
  σ.vars "fe.n" = n ∧ σ.vars "fe.k" = k ∧
  σ.vars "projection.rows" = ProjectionTermOrder.rows k T ∧
  σ.vars "projection.interp" = 2 * T - 1 ∧
  σ.vars "projection.original.end" = 2 * n * k ∧
  σ.vars "fe.source.agent" = i.val ∧ σ.vars "fe.source.good" = g.val

/-- Division and remainder select the term, followed by its two
population formulas and a row-major matrix address. -/
def program : Com :=
  .seq (.assign "projection.copy"
    (.div (.var "projection.t") (.var "projection.rows")))
    (.seq (.assign "projection.local"
      (.remainder (.var "projection.t") (.var "projection.rows")))
      (.seq (.ite (.lt (.var "projection.local") (.var "fe.k"))
        (.assign "projection.row"
          (.add (.mul (.var "fe.k") (.var "fe.source.agent"))
            (.var "projection.local")))
        (.assign "projection.row"
          (.add (.add (.var "projection.original.end")
            (.mul (.var "projection.interp") (.var "fe.source.agent")))
            (.sub (.var "projection.local") (.var "fe.k")))))
        (.seq (.assign "projection.column"
          (.add (.mul (.var "fe.k") (.var "fe.source.good"))
            (.var "projection.copy")))
          (.assign "vec.i"
            (.add (.mul (.var "projection.row") (.var "fe.a"))
              (.var "projection.column"))))))

/-- Numeric workspace margin for one source projection term. -/
def DimensionBound (n k T B : ℕ) : Prop :=
  (expandedAgentCount n k T) ^ 2 + expandedAgentCount n k T +
    n + k + ProjectionTermOrder.rows k T + 2 * n * k + 1 < B

/-- The index program reads only dimensions and does not touch arrays
or either source-pair cursor. Its result is a literal projected term address. -/
theorem program_spec {n k T d : ℕ}
    (hk : 0 < k) (i g : Fin n)
    (t : Fin (ProjectionTermOrder.count k T))
    (B : ℕ) (hDim : DimensionBound n k T B) :
    let ca := finProdFinEquiv.symm t
    let a := ProjectionTermOrder.agent i ca.2
    let j := expandedGoodCode n k T d (.inl (.inl (g, ca.1)))
    Spec B
      (fun σ => Context (k := k) (T := T) i g σ ∧ σ.vars "projection.t" = t.val)
      program
      (fun σ τ => τ.vars "vec.i" = a.val * expandedAgentCount n k T + j.val ∧
        Context (k := k) (T := T) i g τ ∧ τ.arrs = σ.arrs ∧ τ.vars "projection.t" = t.val)
      44 := by
  dsimp only
  let ca := finProdFinEquiv.symm t
  let a := ProjectionTermOrder.agent i ca.2
  let j := expandedGoodCode n k T d (.inl (.inl (g, ca.1)))
  have hRows : 0 < ProjectionTermOrder.rows k T := by
    dsimp [ProjectionTermOrder.rows]
    omega
  have hCopy : ca.1.val = t.val / ProjectionTermOrder.rows k T := by
    simp [ca, finProdFinEquiv]
  have hLocal : ca.2.val = t.val % ProjectionTermOrder.rows k T := by
    simp [ca, finProdFinEquiv]
  have hRow := ProjectionTermOrder.agent_val i ca.2
  have hColumn : j.val = k * g.val + ca.1.val :=
    expandedGoodCode_original_val g ca.1
  have hIndex := RationalMatrixRows.row_index_lt a j
  have hA := a.isLt
  have hJ := j.isLt
  have hC := ca.1.isLt
  have hL := ca.2.isLt
  have hI := i.isLt
  have hG := g.isLt
  have hInput : t.val < B := by
    have hN : 1 ≤ n := Nat.zero_lt_of_lt i.isLt
    have hRowsA : ProjectionTermOrder.rows k T ≤ expandedAgentCount n k T := by
      have hOriginal := Nat.mul_le_mul_left (2 * k) hN
      have hExtra := Nat.mul_le_mul_right (2 * T - 1) hN
      simp only [ProjectionTermOrder.rows, expandedAgentCount, interpolationCount]
      omega
    have hKA : k ≤ expandedAgentCount n k T :=
      (show k ≤ ProjectionTermOrder.rows k T by
        simp [ProjectionTermOrder.rows]).trans hRowsA
    have hTerms : ProjectionTermOrder.count k T ≤ expandedAgentCount n k T * expandedAgentCount n k T :=
      Nat.mul_le_mul hKA hRowsA
    have hBound : expandedAgentCount n k T * expandedAgentCount n k T < B := by
      dsimp [DimensionBound] at hDim
      rw [← pow_two]
      omega
    exact t.isLt.trans_le hTerms |>.trans hBound
  have hIndexB : a.val * expandedAgentCount n k T + j.val < B := by
    dsimp [DimensionBound] at hDim
    nlinarith
  have hA_lt : expandedAgentCount n k T < B := by
    unfold DimensionBound at hDim
    omega
  have hRow_lt : a.val < B := hA.trans hA_lt
  have hColumnProduct_lt : k * g.val < B := by
    have hj : j.val < B := hJ.trans hA_lt
    rw [hColumn] at hj
    omega
  have hRowProduct_lt : a.val * expandedAgentCount n k T < B :=
    (Nat.le_add_right _ _).trans_lt hIndexB
  have hDivProduct_lt :
      (t.val / ProjectionTermOrder.rows k T) * ProjectionTermOrder.rows k T < B :=
    (Nat.div_mul_le_self _ _).trans_lt hInput
  intro σ ⟨hContext, hCursor⟩
  by_cases hOriginal : ca.2.val < k
  · have hOriginalRow : k * i.val + ca.2.val < B := by
      have hEq : a.val = k * i.val + ca.2.val := by
        change (ProjectionTermOrder.agent i ca.2).val = _
        rw [hRow, ite_eq_left hOriginal]
      rwa [hEq] at hRow_lt
    run_vcg
    all_goals simp_all [program, Context, DimensionBound, ca, a, j,
      ProjectionTermOrder.agent_val, ProjectionTermOrder.rows,
      expandedAgentCount, interpolationCount,
      Bop.apply_add, Bop.apply_sub, Bop.apply_mul, Bop.apply_div, ← Nat.mod_eq_sub_div_mul]
    all_goals omega
  · have hEq : a.val = 2 * n * k + (2 * T - 1) * i.val + (ca.2.val - k) := by
      change (ProjectionTermOrder.agent i ca.2).val = _
      rw [hRow, ite_eq_right hOriginal]
    have hInterpRow :
        2 * n * k + (2 * T - 1) * i.val + (ca.2.val - k) < B := by
      rwa [hEq] at hRow_lt
    rw [hEq, hLocal] at hRowProduct_lt
    rw [hEq, hColumn, hLocal, hCopy] at hIndexB
    run_vcg
    all_goals simp_all [program, Context, DimensionBound, ca, a, j,
      ProjectionTermOrder.agent_val, ProjectionTermOrder.rows,
      expandedAgentCount, interpolationCount,
      Bop.apply_add, Bop.apply_sub, Bop.apply_mul, Bop.apply_div, ← Nat.mod_eq_sub_div_mul]
    all_goals omega

end ProjectionTermIndexRAM
end FairDivision.FE.Hardness
