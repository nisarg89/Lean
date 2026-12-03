import OAI.Optimization.LinearProgramming.RAM.RAMFrame

/-! Scalar counterpart of the checked static address-bank frame. -/
set_option autoImplicit false
namespace EF1FPO.LocalDataFrame

open OAI.Optimization.LinearProgramming RAM

def instr (bound : ℕ) : Instr → Bool
  | .const d _ | .copy d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .div d _ _ | .load d _ => decide (d < bound)
  | .store _ _ => false
  | _ => true

def block (bound : ℕ) : Block → Bool
  | .skip => true
  | .op i => instr bound i
  | .seq a b | .branch _ a b => block bound a && block bound b
  | .loop _ body => block bound body

private theorem op_keep {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (op : Instr) (m z : Memory K) (bound j : ℕ)
    (run : ∀ pc, execInstr op (m.atPC pc) = some (z.atPC (pc+1)))
    (static : instr bound op = true) (hj : bound ≤ j) : z.data j = m.data j := by
  have h := congrArg (fun result : Option (State K) => result.map (fun s => s.data j)) (run 0)
  cases op with
  | const d _ | copy d _ | add d _ _ | sub d _ _ | mul d _ _ | load d _ =>
    have hd : d < bound := of_decide_eq_true static
    have hne : j ≠ d := by omega
    simpa only [execInstr,Memory.atPC,State.putData,Option.map_some,Option.some.injEq,
      Function.update_of_ne hne] using h.symm
  | div d a b =>
    by_cases nz : m.data b = 0
    · simp [execInstr,Memory.atPC,nz] at h
    · have hd : d < bound := of_decide_eq_true static
      simpa only [execInstr,Memory.atPC,nz,if_false,State.putData,Option.map_some,Option.some.injEq,
        Function.update_of_ne (by omega : j ≠ d)] using h.symm
  | store _ _ => contradiction
  | addrStore _ _ | addrConst _ _ | addrCopy _ _ | incr _ _ | decr _ _ | addrLoad _ _ =>
    simpa [execInstr,Memory.atPC,State.putIndex] using h.symm
  | branchLT _ _ _ _ | branchAddrLT _ _ _ _ | jump _ | halt _ =>
    simpa [execInstr,Memory.atPC,State.putIndex] using h.symm

theorem keep {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {safe : Memory K → Prop} {b : Block} {m z : Memory K} {k bound j : ℕ}
    (run : Block.Eval safe b m k z) (static : block bound b = true) (hj : bound ≤ j) :
    z.data j = m.data j := by
  induction run with
  | skip => rfl
  | op _ _ h => exact op_keep _ _ _ bound j h static hj
  | seq _ _ ih1 ih2 =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp static
    exact (ih2 h2).trans (ih1 h1)
  | branchTrue _ _ ih => exact ih (Bool.and_eq_true_iff.mp static).1
  | branchFalse _ _ ih => exact ih (Bool.and_eq_true_iff.mp static).2
  | loopFalse => rfl
  | loopTrue _ _ _ ih1 ih2 => exact (ih2 static).trans (ih1 static)

end EF1FPO.LocalDataFrame
