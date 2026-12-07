import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowQueries
import ArithmeticPrograms.LinearProgramming.OptimalPrimalWordFP
import ArithmeticPrograms.LinearProgramming.UniformLaxSolverFP

/-! Execute both flow LPs in bit complexity and read the signed first optimum directly from the primal. -/
set_option autoImplicit false
namespace FairDivision.FE.BoundedFlowWordCalls
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open Lax109476.RationalEncoding Lax109476.RationalCertificates BoundedFlowProgram BoundedFlowQueries
abbrev W := List Bool
noncomputable def first (write : W → W) := UniformLaxSolverFP.run ∘ write
noncomputable def value (edges : W → ℕ) (write : W → W) (z : W) :=
  run .sub (OptimalPrimalWordFP.read edges (first write) z) (OptimalPrimalWordFP.read (fun z => edges z+1) (first write) z)
noncomputable def runBoth (edges : W → ℕ) (write fix : W → W) (z : W) :=
  UniformLaxSolverFP.run (fix (pair z (value edges write z)))

theorem runBoth_fp {edges : W → ℕ} {write fix : W → W} (he : UnaryFn edges) (hw : write∈FP) (hf : fix∈FP) :
    runBoth edges write fix∈FP := by
  have solve : first write∈FP := mem_FP_comp hw UniformLaxSolverFP.run_fp
  have val : value edges write∈FP := run_mem_FP .sub (OptimalPrimalWordFP.read_fp he solve)
    (OptimalPrimalWordFP.read_fp (he.add (UnaryFn.const 1)) solve)
  exact mem_FP_comp (mem_FP_comp (mem_FP_pair id_mem_FP val) hf) UniformLaxSolverFP.run_fp

theorem runBoth_exact {n k : ℕ} (D : Data n k) (b : ℕ) (hb : 1<b) (hc : ∀ e,D.cap e<b)
    (hd : D.secondary=BoundedFlowRadix.tie b) (hh : ∃ y,BoundedRationalFlowFeasible D.tail D.head D.supply D.cap y)
    (edges : W → ℕ) (write fix : W → W) (z : W) (he : edges z=k)
    (h0 : write z=block (encodeProgram (program D none)))
    (h1 : ∀ t : ℚ, fix (pair z (rat t))=block (encodeProgram (program D (some t)))) :
    ∃ y : Fin (k+2) → ℚ, ∃ f : Fin (nr n k) → ℚ,
      runBoth edges write fix z=block (encodeCertificate (.optimal y f)) ∧
      let h:=flow (named y)
      BoundedRationalFlowFeasible D.tail D.head D.supply D.cap h ∧ BoundedFlowUniqueOptimum.IntegralFlow h ∧
      ∀ a, BoundedRationalFlowFeasible D.tail D.head D.supply D.cap a →
        boundedFlowObjective D.primary a ≤ boundedFlowObjective D.primary h := by
  obtain ⟨x,y,d,f,hx,hy,rest⟩:=two_calls D b hb hc hd hh
  have r : first write z=block (encodeCertificate (.optimal x d)) := by
    rw [first,Function.comp_apply,h0,block,UniformLaxSolverFP.run_exact,hx]
    rfl
  let u : Fin (k+2):=finSumFinEquiv (.inr (0:Fin 2))
  let v : Fin (k+2):=finSumFinEquiv (.inr (1:Fin 2))
  have hu : edges z=u.val := by simpa [u] using he
  have hv : edges z+1=v.val := by simp [v,he]
  have val : value edges write z=rat (result (named x)) := by
    rw [value,OptimalPrimalWordFP.read_correct x d u _ _ z hu r,
      OptimalPrimalWordFP.read_correct x d v _ _ z hv r,run_rat]
    rfl
  refine ⟨y,f,?_,rest⟩
  rw [runBoth,val,h1,block,UniformLaxSolverFP.run_exact,hy]
  rfl
end FairDivision.FE.BoundedFlowWordCalls
