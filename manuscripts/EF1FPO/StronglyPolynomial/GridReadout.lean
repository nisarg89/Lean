import EF1FPO.StronglyPolynomial.PrimitiveNames
import OAI.Optimization.LinearProgramming.RAM.StrideCopy
import OAI.Optimization.LinearProgramming.RAM.CallableBootOps

/-! Deliver the exact powered grid vector to the caller's runtime output slice. -/
set_option autoImplicit false
namespace EF1FPO.GridReadout

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open EF1FPO.NativePrimitiveNames
open V5NativeExactReadout (reindex)
abbrev Mem := Memory ℚ

def boot : List Boot.AddressOp := [.copy 710 668,.copy 712 566,.copy 716 552]
def block : Block := .seq (Boot.program boot) (StrideCopy.block false 710 712 714 716 38 1 1)
def fragment : Fragment := .ofBlock block

theorem run (I : Instance) (b : I.Agent → ℚ) (phi : ℚ) (hb : ∀ i, 0 < b i) (hp : 1 ≤ phi)
    (out : V5Exact.Output I.n (gridCount I))
    (good : V5Exact.Correct (reindex (gridNames I) (V5Grid.Solver.system I b phi)) (gridFactors I b phi) out)
    (P : ℚ → Prop) (m : Mem) (safe : m.AllData P) (count : m.index 552 = I.n)
    (r : ∀ i : I.Agent, m.data (m.index 668+i.val) = out.products i)
    (high : 64 ≤ m.index 566) (sep : m.index 566+I.n ≤ m.index 668) :
    ∃ t, fragment.Run P m (7*I.n+5) t ∧
      IsGreatest {w | V5Grid.PoweredPostfixed I b phi w} (fun i => (t.data (m.index 566+i.val) : ℝ)) ∧
      (∀ j, j ≠ 38 → (j < m.index 566 ∨ m.index 566+I.n ≤ j) → t.data j = m.data j) ∧
      ∀ j, j ∉ ([710,712,714,716] : List ℕ) → t.index j = m.index j := by
  let a := Boot.applyOps boot m
  have enter := Boot.ops_spec P boot m safe
  have A : a.index 710 = m.index 668 := by simp [a,boot,Boot.applyOps,Boot.AddressOp.apply]
  have B : a.index 712 = m.index 566 := by simp [a,boot,Boot.applyOps,Boot.AddressOp.apply]
  have n : a.index 716 = I.n := by simp [a,boot,Boot.applyOps,Boot.AddressOp.apply,count]
  obtain ⟨t,copy,vals,data,_,_,_,ix⟩ := StrideCopy.block_correct P a false 710 712 714 716 38 1 1 I.n
    enter.safe_end n (by decide) (by decide) (by intro h; cases h)
    (by intro j hj; simp [A,StrideCopy.address_forward]; omega)
    (by intro j hj; simp [B,StrideCopy.address_forward]; omega)
    (by intro k j hj hk; simp [A,B,StrideCopy.address_forward]; omega)
  have code : fragment.Run P m (3+(I.n*(1+1+5)+2)) t :=
    Fragment.Run.ofBlock (enter.seq copy)
  refine ⟨t,code.mono (by omega),?_,?_,?_⟩
  · have output (i : I.Agent) : t.data (m.index 566+i.val) = out.products i := by
      simpa [A,B,StrideCopy.address_forward,a,r] using vals i.val i.isLt
    simpa only [output] using grid_solution I b phi hb hp out good
  · intro j small outside
    have f := data j small (by intro i hi; simp [B,StrideCopy.address_forward]; omega)
    simpa [a] using f
  · intro j free
    simp [not_or] at free
    rw [ix _ free.1 free.2.1 free.2.2.1]
    simp [a,boot,Boot.applyOps,Boot.AddressOp.apply,free.1,free.2.1,free.2.2.2]

end EF1FPO.GridReadout
