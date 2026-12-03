import EF1FPO.StronglyPolynomial.StrictCall

/-! Initialize the physical strict recorder after the ordinary geometric setup. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.StrictBoot

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open StrictCall (Mem initializeRecorder)

theorem run (m : Mem) (P : ℚ → Prop) (safe : m.AllData P) (zero : P 0) (slot : Option ℕ) :
    ∃ t, initializeRecorder.Run P m 4 t ∧ RecordedRivals.External t slot [] ∧
      t.data (m.index 690)=0 ∧ (∀ j, j ≠ 14 → j ≠ m.index 690 → t.data j=m.data j) ∧
      ∀ j, j ≠ 686 → j ≠ 688 → t.index j=m.index j := by
  let a := m.putIndex 686 0
  let b := a.putIndex 688 0
  let c := b.putData 14 0
  let t := c.putData (m.index 690) 0
  have cs : c.AllData P := safe.putData _ zero
  have ts : t.AllData P := cs.putData _ zero
  have e₁ : Block.Eval (Memory.AllData P) (.op (.addrConst 686 0)) m 1 a :=
    .op_addrConst _ _ _ safe safe
  have e₂ : Block.Eval (Memory.AllData P) (.op (.addrConst 688 0)) a 1 b :=
    .op_addrConst _ _ _ safe safe
  have e₃ : Block.Eval (Memory.AllData P) (.op (.const 14 0)) b 1 c :=
    .op_const _ _ _ safe cs
  have e₄ : Block.Eval (Memory.AllData P) (.op (.store 690 14)) c 1 t := by
    have ix : c.index 690=m.index 690 := by simp [c,b,a]
    have dat : c.data 14=0 := by simp [c]
    simpa only [ix,dat] using Block.Eval.op_store c 690 14 cs (cs.putData _ (cs 14))
  refine ⟨t,Fragment.Run.ofBlock (e₁.seq (e₂.seq (e₃.seq (e₄.seq (.skip ts))))),?_,?_,?_,?_⟩
  · cases slot <;> simp [t,c,b,a,RecordedRivals.External,V5StrictRecorder.rootAt]
  · simp [t]
  · intro i h₁ h₂; simp [t,c,b,a,h₁,h₂]
  · intro i h₁ h₂; simp [t,c,b,a,h₁,h₂]

end EF1FPO.StronglyPolynomial.StrictBoot
