import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphTransposePrefix
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed row-major transposition index

The source edge at flat position `graph.i` has row `graph.i / graph.n`
and column `graph.i % graph.n`.  The fixed IMP+ command computes the
transposed destination `column * graph.n + row`.  This command is shared
by every cell of the dense graph transpose and has a constant cost.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphTransposeIndexRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Quotient, remainder, and transposed row-major destination. -/
def setTransposeIndex : Com :=
  .seq
    (.assign "graph.row" (.div (.var "graph.i") (.var "graph.n")))
    (.seq
      (.assign "graph.col"
        (.sub (.var "graph.i")
          (.mul (.var "graph.row") (.var "graph.n"))))
      (.assign "graph.dest"
        (.add (.mul (.var "graph.col") (.var "graph.n"))
          (.var "graph.row"))))

/-- Exact cost and index identity for one source position. -/
theorem setTransposeIndex_spec {n : ℕ}
    (k : Fin (n * n)) (B : ℕ)
    (hB : n * n + n + 1 < B) :
    Spec B
      (fun σ => σ.vars "graph.i" = k.val ∧
        σ.vars "graph.n" = n)
      setTransposeIndex
      (fun σ τ =>
        τ.vars "graph.i" = k.val ∧
        τ.vars "graph.n" = n ∧
        τ.vars "graph.row" = k.val / n ∧
        τ.vars "graph.col" = k.val % n ∧
        τ.vars "graph.dest" = (swapFlatIndex n k).val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out ∧
        τ.arrs = σ.arrs)
      16 := by
  have hn : 0 < n := by
    by_contra h
    have hz : n = 0 := by omega
    subst n
    exact (Nat.not_lt_zero k.val) k.isLt
  have hkB : k.val < B := k.isLt.trans (by omega)
  have hnB : n < B := by omega
  have hrowB : k.val / n < B :=
    (Nat.div_le_self _ _).trans_lt hkB
  have hmulB : (k.val / n) * n < B :=
    (Nat.div_mul_le_self _ _).trans_lt hkB
  have hcolB : k.val - (k.val / n) * n < B :=
    (Nat.sub_le _ _).trans_lt hkB
  have hdestB : (k.val % n) * n + k.val / n < B := by
    have hcol : k.val % n < n := Nat.mod_lt _ hn
    have hrow : k.val / n < n := by
      apply (Nat.div_lt_iff_lt_mul hn).2
      simpa [Nat.mul_comm] using k.isLt
    nlinarith
  have hprodB : (k.val % n) * n < B :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hdestB
  have hmod : k.val - (k.val / n) * n = k.val % n := by
    simpa [Nat.mul_comm] using
      (Nat.mod_eq_sub_mul_div (x := k.val) (k := n)).symm
  rintro σ ⟨hi, hnσ⟩
  have hrun : ∃ τ, Run B setTransposeIndex σ τ 16 ∧
      τ.vars "graph.row" = k.val / n ∧
      τ.vars "graph.col" = k.val % n ∧
      τ.vars "graph.dest" = (k.val % n) * n + k.val / n := by
    run_vcg
    all_goals simp_all [setTransposeIndex, Env.setVar,
      Bop.apply_div, Bop.apply_mul, Bop.apply_sub,
      Bop.apply_add, hmod] <;> exact hprodB
  obtain ⟨τ, hr, hrow, hcol, hdest⟩ := hrun
  refine ⟨τ, hr, ?_, ?_, hrow, hcol, ?_, ?_, ?_, ?_⟩
  · exact (hr.frame_var "graph.i" (by decide)).trans hi
  · exact (hr.frame_var "graph.n" (by decide)).trans hnσ
  · simpa [swapFlatIndex_val] using hdest
  · exact hr.frame_inp (by decide)
  · exact hr.out_eq (by decide)
  · exact hr.frame_arrs_eqOn (by decide)

end GraphTransposeIndexRAM
end FairDivision.FE.Hardness
