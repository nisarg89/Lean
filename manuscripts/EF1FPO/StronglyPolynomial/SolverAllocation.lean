import EF1FPO.StronglyPolynomial.RuntimeWorkspace
import EF1FPO.StronglyPolynomial.ParametricBudgetRAM

/-! Compute the native inner budget from the original public dimensions
before the prepared-input solver allocator reads index 684. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.SolverAllocation
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeSearchSetup (Mem Safe)

def budgetPorts : V5ParametricBudgetRAM.Ports 720 := ⟨41,42,684⟩

def fragment (grid : Bool) (C e : ℕ) : Fragment :=
  (V5ParametricBudgetRAM.fragment budgetPorts C e).seq (RuntimeWorkspace.fragment grid)

instance (grid : Bool) (C e : ℕ) : (fragment grid C e).FixedAccess := by
  unfold fragment
  letI := V5ParametricBudgetRAM.fixedAccess budgetPorts C e
  infer_instance

theorem fragment_correct (grid : Bool) (C e N M n m root val rho weight Y W : ℕ) (s : Mem)
    (safe : Safe W s) (publicN : s.index 41=N) (publicM : s.index 42=M)
    (rows : s.index 8=n) (cols : s.index 6=m) (rootAt : s.index 46=root)
    (valuations : s.index 11=val) (ratios : s.index 13=rho) (centers : s.index 45=weight)
    (box : n ≤ Y ∧ m ≤ Y ∧ root ≤ Y ∧ val ≤ Y ∧ rho ≤ Y ∧ weight ≤ Y ∧ RAM.polyBound C e (N+M) ≤ Y) :
    ∃ a t, (fragment grid C e).Run (fun q : ℚ => ratBits q ≤ W) s
      ((V5ParametricBudgetRAM.setupPoly budgetPorts C e).eval (N+M)+(RuntimeWorkspace.clock grid).eval Y) t ∧
      V5ParametricBudgetRAM.Ready budgetPorts C e N M s a ∧
      RuntimeWorkspace.Placement grid n m root val rho weight (RAM.polyBound C e (N+M)) a t := by
  let P := fun q : ℚ => ratBits q ≤ W
  have sep : V5ParametricBudgetRAM.Separate budgetPorts := ⟨by decide,by decide,by decide⟩
  obtain ⟨a,alloc,measure⟩ := V5ParametricBudgetRAM.run_setup budgetPorts C e N M sep s P safe publicN publicM
  have input : RuntimeWorkspace.Raw n m root val rho weight (RAM.polyBound C e (N+M)) a := by
    refine ⟨?_,?_,?_,?_,?_,?_,measure.ordinal⟩
    · exact (measure.lowFrame 8 (by decide)).trans rows
    · exact (measure.lowFrame 6 (by decide)).trans cols
    · exact (measure.lowFrame 46 (by decide)).trans rootAt
    · exact (measure.lowFrame 11 (by decide)).trans valuations
    · exact (measure.lowFrame 13 (by decide)).trans ratios
    · exact (measure.lowFrame 45 (by decide)).trans centers
  obtain ⟨t,run,ready⟩ := RuntimeWorkspace.fragment_correct grid n m root val rho weight _ Y W a input alloc.safe_end box
  exact ⟨a,t,alloc.seq run,measure,ready⟩

end EF1FPO.StronglyPolynomial.SolverAllocation
