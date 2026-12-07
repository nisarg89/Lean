import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedWordMatrix
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedWordLinear
import ArithmeticPrograms.LinearProgramming.UniformLaxSolverFP

/-! The physical binary LP input, including the header, matrix, right side and objective. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.FoldedWordProgram
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime FoldedPriceProgram FoldedNativeInput
abbrev W := List Bool
def rows (z : W) := constraints (agents z) (items z) (depth z)
def cols (z : W) := columnCount (agents z) (items z) (depth z)
noncomputable def word := UniformLaxProgramFP.table rows cols FoldedWordMatrix.word FoldedWordLinear.rhs FoldedWordLinear.cost

theorem word_fp : word∈FP := by
  obtain ⟨hn, hm, hk⟩ := dimensions
  have nf := hn.add hm
  have ct := nf.mul (hk.add (UnaryFn.const 1))
  have ds := nf.mul hk
  exact UniformLaxProgramFP.table_fp ((hn.mul hm).add (hn.add (hn.add (ct.add (ds.add ds)))))
    (ct.add hn) FoldedWordMatrix.word_fp FoldedWordLinear.rhs_fp FoldedWordLinear.cost_fp
theorem word_exact {n m k : ℕ} (M lam : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :
    word (source k M lam w v) = UniformLaxProgramFP.chunk
      (Lax109476.RationalEncoding.encodeProgram (program k v w M lam)) := by
  apply UniformLaxProgramFP.table_agrees _ _ _ _ _ _ (program k v w M lam)
  · simp [rows,agents,items,depth,tail,source]
  · simp [cols,agents,items,depth,tail,source]
  · intro i j
    obtain ⟨r,rfl⟩ := (rowIndex n m k).surjective i
    exact FoldedWordMatrix.word_exact M lam v w r j
  · intro i
    obtain ⟨r,rfl⟩ := (rowIndex n m k).surjective i
    exact FoldedWordLinear.rhs_exact M lam v w r
  · exact FoldedWordLinear.cost_exact M lam v w

noncomputable def solve := UniformLaxSolverFP.run ∘ word
theorem solve_fp : solve∈FP := mem_FP_comp word_fp UniformLaxSolverFP.run_fp
theorem solve_exact {n m k : ℕ} (M lam : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :
    solve (source k M lam w v) = UniformLaxProgramFP.chunk
      (Lax109476Proofs.RamUniformSolver.solve (Lax109476.RationalEncoding.encodeProgram (program k v w M lam)))  := by
  unfold solve Function.comp
  rw [word_exact]
  exact UniformLaxSolverFP.run_exact _
end FairDivision.FE.MixedManna.FoldedWordProgram
